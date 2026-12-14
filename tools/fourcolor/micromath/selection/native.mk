# Included after the pinned Micromath Makefile, from its checkout.
$(OUT)/statement $(OUT)/derive: $(SRC)/shell.h

$(OUT)/statement: $(SRC)/build.c build/kernel.o build/theorem-dump.o build/snapshot.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $(filter-out %.h,$^) -o $@

$(OUT)/derive: $(SRC)/prove.c $(BOOLEAN) build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $(RECORD_FLAGS) $(filter-out %.h,$^) -o $@
