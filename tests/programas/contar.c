#include <stdio.h>
int main(void) {
    long l = 0, p = 0, c = 0;
    int ch, dentro = 0;
    while ((ch = getc(stdin)) != EOF) {
        c++;
        if (ch == '\n') l++;
        if (ch == ' ' || ch == '\n' || ch == '\t') dentro = 0;
        else if (!dentro) { dentro = 1; p++; }
    }
    fprintf(stdout, "%ld %ld %ld\n", l, p, c);
    if (c == 0) { fputs("vacio\n", stderr); return 3; }
    fflush(stdout);
    return 0;
}
