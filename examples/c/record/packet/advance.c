struct Packet {
    unsigned int kind;
    unsigned long length;
    void *data;
};

void advance(struct Packet *packet) {
    packet->length++;
}
