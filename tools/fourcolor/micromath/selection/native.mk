# Included after the pinned Micromath Makefile, from its checkout.
$(OUT)/statement: $(SRC)/build.c build/kernel.o build/theorem-dump.o build/snapshot.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $^ -o $@

$(OUT)/derive: $(SRC)/prove.c $(BOOLEAN) build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $(RECORD_FLAGS) $^ -o $@
