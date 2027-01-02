typedef struct Node Node;
enum state { STOPPED = 1, RUNNING = 7 };
struct Node {
    Node *next;
    enum state state;
    unsigned int pending;
};
void finish(Node *tail, enum state st, Node *head) {
    head->state = st;
    head->pending--;
    head->next = tail;
}
