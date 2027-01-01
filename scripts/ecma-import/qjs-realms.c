// Optional Script host for the Test262 files that create another realm.
// Each context has its own intrinsics but shares the runtime and its values.
#include <stdio.h>
#include <stdlib.h>
#include <quickjs.h>
#include <quickjs-libc.h>

struct realm {
    JSContext *ctx;
    struct realm *next;
};

static struct realm *realms;

static JSValue new_global(JSContext *caller, JSValueConst self,
                          int argc, JSValueConst *argv)
{
    (void)self;
    (void)argc;
    (void)argv;
    struct realm *entry = malloc(sizeof *entry);
    if (!entry)
        return JS_ThrowOutOfMemory(caller);
    entry->ctx = JS_NewContext(JS_GetRuntime(caller));
    if (!entry->ctx) {
        free(entry);
        return JS_ThrowOutOfMemory(caller);
    }
    entry->next = realms;
    realms = entry;
    return JS_GetGlobalObject(entry->ctx);
}

static int script(JSContext *ctx, const char *path)
{
    js_std_add_helpers(ctx, 0, NULL);
    JSValue global = JS_GetGlobalObject(ctx);
    int ok = JS_SetPropertyStr(ctx, global, "newGlobal",
                               JS_NewCFunction(ctx, new_global, "newGlobal", 0));
    JS_FreeValue(ctx, global);
    if (ok < 0)
        return 1;
    size_t size;
    uint8_t *code = js_load_file(ctx, &size, path);
    if (!code) {
        perror(path);
        return 1;
    }
    JSValue result = JS_Eval(ctx, (const char *)code, size, path, JS_EVAL_TYPE_GLOBAL);
    js_free(ctx, code);
    if (JS_IsException(result)) {
        js_std_dump_error(ctx);
        return 1;
    }
    JS_FreeValue(ctx, result);
    js_std_loop(ctx);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc != 2) {
        fprintf(stderr, "usage: %s file.js\n", argv[0]);
        return 2;
    }
    JSRuntime *rt = JS_NewRuntime();
    if (!rt)
        return 1;
    js_std_init_handlers(rt);
#ifdef TEST262_MODULES
    // Use the same loader as the 2026 QuickJS shell. Earlier builds
    // support the realm tests but lack this module attributes API.
    JS_SetModuleLoaderFunc2(rt, NULL, js_module_loader, js_module_check_attributes, NULL);
#endif
    JSContext *ctx = JS_NewContext(rt);
    int status = ctx ? script(ctx, argv[1]) : 1;
    js_std_free_handlers(rt);
    while (realms) {
        struct realm *entry = realms;
        realms = entry->next;
        JS_FreeContext(entry->ctx);
        free(entry);
    }
    if (ctx)
        JS_FreeContext(ctx);
    JS_FreeRuntime(rt);
    return status;
}
