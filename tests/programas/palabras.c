#include <ctype.h>
#include <stdio.h>
#include <string.h>
int main(void) {
    char t[] = "el veloz zorro marron salta sobre el perro perezoso";
    int letras[26] = {0}, n = 0;
    for (char *p = strtok(t, " "); p; p = strtok(NULL, " ")) {
        n++;
        size_t l = strlen(p);
        for (size_t i = 0; i < l; i++) if (isalpha((unsigned char)p[i])) letras[p[i] - 'a']++;
        p[0] = (char)toupper((unsigned char)p[0]);
        printf("%s(%zu) ", p, l);
    }
    printf("\n%d palabras\n", n);
    for (int i = 0; i < 26; i++) if (letras[i] > 3) printf("%c=%d ", 'a' + i, letras[i]);
    putchar('\n');
    return 0;
}
