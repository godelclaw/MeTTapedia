# Use the stock prover libraries. The two checkers are separate binaries.
$(OUT)/lift: $(SRC)/lift.c $(BOOLEAN) build/proof-stream.o build/prover/core/export.o \
  build/prover/core/record.o build/sat/proving-clauses.o build/sat/equality.o $(SAT_LRAT)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(RECORD_FLAGS) $^ -o $@

$(OUT)/join: $(SRC)/link.c build/proof-stream.o build/kernel.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $^ -o $@

$(OUT)/instance: $(SRC)/instance.c $(BOOLEAN) build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $(RECORD_FLAGS) $^ -o $@

$(OUT)/six_column: $(SRC)/six_column.c $(BOOLEAN) build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $(RECORD_FLAGS) $^ -o $@

$(OUT)/ring_pair: $(SRC)/ring_pair.c $(BOOLEAN) build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $(RECORD_FLAGS) $^ -o $@

$(OUT)/mixed_fan: $(SRC)/mixed_fan.c $(BOOLEAN) build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $(RECORD_FLAGS) $^ -o $@

$(OUT)/loom: $(SRC)/loom.c $(BOOLEAN) build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $(RECORD_FLAGS) $^ -o $@
