int main(void) {
    register unsigned long value asm("%rdx");
    int status;
    asm volatile("mov $42, %%edx; xor %%eax, %%eax" : "=a"(status), "=r"(value));
    return status || value != 42;
}
