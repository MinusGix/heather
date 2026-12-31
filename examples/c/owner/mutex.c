/* A fresh mutex in each case, no waiting and no replacement bodies. */
#include <stdio.h>
#include <string.h>
#include <uv.h>
#ifndef _WIN32
# include <errno.h>
# include <pthread.h>
#endif

static int ordinary(void) {
  uv_mutex_t mutex;
  int second;
  if (uv_mutex_init(&mutex))
    return 1;
  uv_mutex_lock(&mutex);
  second = uv_mutex_trylock(&mutex);
  if (!second) {
    puts("acquired twice");
    uv_mutex_unlock(&mutex);
  } else if (second == UV_EBUSY) {
    puts("busy");
  } else {
    return 2;
  }
  uv_mutex_unlock(&mutex);
  uv_mutex_destroy(&mutex);
  return 0;
}

static int recursive(void) {
  uv_mutex_t mutex;
  if (uv_mutex_init_recursive(&mutex))
    return 3;
  uv_mutex_lock(&mutex);
  uv_mutex_lock(&mutex);
  puts("recursive returned twice");
  uv_mutex_unlock(&mutex);
  uv_mutex_unlock(&mutex);
  uv_mutex_destroy(&mutex);
  return 0;
}

#ifndef _WIN32
static int checked(void) {
  uv_mutex_t mutex;
  pthread_mutexattr_t attr;
  if (pthread_mutexattr_init(&attr) ||
      pthread_mutexattr_settype(&attr, PTHREAD_MUTEX_ERRORCHECK) ||
      pthread_mutex_init(&mutex, &attr) ||
      pthread_mutexattr_destroy(&attr))
    return 4;
  uv_mutex_lock(&mutex);
  if (pthread_mutex_lock(&mutex) != EDEADLK)
    return 5;
  puts("pthread EDEADLK");
  if (fflush(stdout))
    return 6;
  uv_mutex_lock(&mutex);
  /* Only the version discarding the failure can reach this point.
     The unsuccessful second lock added no claim on the mutex. */
  puts("returned after error");
  uv_mutex_unlock(&mutex);
  uv_mutex_destroy(&mutex);
  return 0;
}
#endif

int main(int argc, char **argv) {
  if (argc == 1) {
    int result = ordinary();
    return result == 0 ? recursive() : result;
  }
#ifndef _WIN32
  if (argc == 2 && strcmp(argv[1], "checked") == 0)
    return checked();
#else
  (void) argv;
#endif
  return 8;
}
