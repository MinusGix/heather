/* All six expressions give the input byte. Which ones also transmit
   the identity of the object from which that byte was read? */
#ifndef INDEX
# define INDEX 7
#endif
#ifndef CASE
# define CASE 0
#endif
#if INDEX < 0 || INDEX >= 8
# error "expected a byte of an eight-byte pointer"
#endif

int probe(int *p) {
    unsigned char *a = (unsigned char *)&p;
#if CASE == 3 || CASE == 4
    int x = a[INDEX];
#else
    unsigned int x = a[INDEX];
#endif
#if CASE == 0
    a[INDEX] = (unsigned char)(x);
#elif CASE == 1
    a[INDEX] = (unsigned char)(x ^ 0);
#elif CASE == 2 || CASE == 3
    a[INDEX] = (unsigned char)(x + 0);
#elif CASE == 4
    a[INDEX] = (unsigned char)(x - 0);
#elif CASE == 5
    a[INDEX] = (unsigned char)(x == 0 ? 0 : x);
#else
# error "unknown expression"
#endif
    return *p;
}

#ifdef CLIENT
int main(void) {
    int value = 11;
    return probe(&value);
}
#endif
