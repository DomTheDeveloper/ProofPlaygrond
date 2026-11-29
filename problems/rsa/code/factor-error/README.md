# Factor-error computations

From this directory, the following commands use the Python standard library.

~~~sh
python audit.py
python score_grid.py
python replay.py /tmp/factor-error-study
~~~

The first command verifies the two small factorizations, both full-size controls, the transferred guesses, the 2,048-center pass, the small-divisor scan, the first million half-sums and the cost estimates. It prints stable JSON. The second scores all centers for 192 identifiable held-out products. The expected outputs are in the [evidence folder](../../artifacts/factor-error/).

The third command restores the complete historical working tree to a new or empty directory. It checks the SHA-256 and byte count of all 223 original files. Keep the original relative paths when running a historical script. This is necessary because the scripts locate their data and companion sources relative to themselves. The 40 original Python programs and eight C/C++ sources live here. Rows tagged as experimental data in the manifest are drawn from the data ZIP.

To repeat the four independent verification entry points after restoration, run the following from the restored directory.

~~~sh
(cd interval-study && python verify.py)
(cd sum-study && python verify.py)
(cd lift-study && python verify.py)
(cd case21-focus && python verify.py)
~~~

Each study's restored README gives its optional plotting, GMP and generator dependencies. The four commands above verified the archived outcomes in this edition. Re-running the generator, training the models, or repeating the large C++ order and ratio scans are separate operations. The original studies include those instructions and exact input parameters.
