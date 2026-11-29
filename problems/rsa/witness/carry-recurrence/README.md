# Carry recurrence evidence

[The 24 labeled products](results.json) supply the operand bits used to reconstruct each raw convolution. At column i, add the incoming carry to the convolution coefficient, keep its parity as the product bit, and divide the remainder by two for the outgoing carry. [Marked columns](marked_example.json), [disjoint inconsistency blocks](rounded_witnesses.json) and [all tested widths on ordinary controls](all_widths.json) record three different checks. [Replay](../../code/carry-recurrence/verify.py).
