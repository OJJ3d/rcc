extern int hidden_data[] __attribute__((visibility("hidden")));
extern int public_data[];
int *hidden_pointer(void) { return hidden_data; }
int *public_pointer(void) { return public_data; }
extern int unused_data[] __attribute__((visibility("hidden")));
