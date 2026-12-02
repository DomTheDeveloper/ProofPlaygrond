# Formal component receipts

By **Dom the Developer** · December 2, 2026

The final portable build and public-theorem inventory are recorded in
[../lean-verification.json](../lean-verification.json). The new project has
43 public theorems: 32 count/moment/block/window theorems and 11 exact
quotient-envelope theorems.

This directory preserves two earlier completed component audits. Their
mathematical sources were copied byte for byte into the integrated project.
The 32-theorem explanation in COUNT_FORMAL_SCOPE.md describes that component;
its original scratch verifier and paths are development provenance. Use the
[final verifier](../../../lean/projects/reverse-route-blocks/verify.py) to
rebuild the published project, rather than treating scratch paths as portable.

The Euclidean counting and moment implementations have separate written
correctness/cost analysis and numerical checks. These formal files prove the
mathematical specifications, their multiplication-block connection, the
conditional product certificate, and the exact boundary-update behavior.
They do not prove a general efficient factor selector from N alone.
