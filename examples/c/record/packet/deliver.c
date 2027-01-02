struct Packet {
    unsigned int kind;
    unsigned long length;
    void *data;
};

void describe(unsigned int kind, unsigned long length, struct Packet *p, void *data);
void advance(struct Packet *packet);

void deliver(unsigned int kind, unsigned long length, struct Packet *p, void *data) {
    describe(kind, length, p, data);
    advance(p);
}
