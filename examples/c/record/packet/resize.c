struct Packet {
    unsigned int kind;
    unsigned long length;
    void *data;
};

void resize(struct Packet *p, unsigned long length) {
    p->length = length;
}
