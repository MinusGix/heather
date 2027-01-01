typedef unsigned long counter_t;
typedef void (*callback)(void);
enum state { BUSY = 7 };
struct Counters {
    counter_t count;
};
struct Request {
    enum state status;
    struct Counters active;
    callback notify;
    void *data;
};

void activate(struct Request *p, callback done) {
    (p)->status = (BUSY);
    p->active.count++;
    p->notify = done;
    p->data = 0;
}
