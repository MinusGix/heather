struct Packet {
    unsigned int kind;
    unsigned long length;
    void *data;
};

void describe(unsigned int kind, unsigned long length, struct Packet *p, void *data) {
    p->data = data;
    p->length = length;
    p->kind = kind;
}
