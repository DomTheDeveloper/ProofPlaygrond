#!/usr/bin/env python3
"""Check the frozen paper, its tables, and the published source receipts.

Requires Python 3.10+ and Poppler's pdfinfo and pdftotext on PATH. Paths are
relative to this script, so the command can run from any working directory.
This does not rebuild, render, inspect, benchmark, or compile Lean. It checks
the hashes recorded by the existing visual review and writes a separate data
verification receipt; it never creates a new visual-inspection claim.

Public byline: Dom the Developer.
"""
import argparse
import hashlib
import json
from math import isqrt
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
RSA = HERE.parents[1]
PAPER = RSA / 'papers/reverse-route-scaling'
ARTIFACTS = RSA / 'artifacts/reverse-route-scaling'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path):
    return json.loads(path.read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path,
                        default=ARTIFACTS/'paper-data-verification.json',
                        help='Separate output receipt; never the frozen visual-review receipt.')
    args = parser.parse_args()
    review_path = ARTIFACTS/'paper-verification.json'
    require(args.output.resolve() != review_path.resolve(),
            'The frozen visual-review receipt cannot be the output path.')
    for tool in ('pdfinfo', 'pdftotext'):
        require(shutil.which(tool) is not None,
                f'{tool} is required; install the Poppler command-line utilities.')

    review = load(review_path)
    tex_path, pdf_path = PAPER/'paper.tex', PAPER/'paper.pdf'
    require(sha(tex_path) == review['paper_tex_sha256'], 'TeX differs from the reviewed source.')
    require(sha(pdf_path) == review['paper_pdf_sha256'], 'PDF differs from the reviewed PDF.')
    require(review['all_pages_visually_inspected'] is True,
            'The frozen review does not record a completed visual inspection.')
    require(review['two_pass_compile_clean'] is True and not review['tex_warnings'],
            'The frozen review does not record a clean build.')
    require([p['page'] for p in review['rendered_pages']] == list(range(1,review['page_count']+1)),
            'The frozen review does not cover every page.')
    source = tex_path.read_text()
    require(not re.search(r'\\(?:input|include|includegraphics)\s*[\[{]',source),
            'The paper source has an external input dependency.')
    require(r'\author{Dom the Developer}' in source, 'Unexpected TeX byline.')
    require(not re.search(r'\b(?:TODO|TBD|PLACEHOLDER)\b',source), 'Unresolved manuscript placeholder.')

    witness_path = ARTIFACTS/'obstruction/n4_top14_detour_11_2.json'
    witness = load(witness_path)
    rows = witness['routes']
    all_words = [x for row in rows for x in row['words']]
    require(len(all_words) == len(set(all_words)) == 79, 'Route words are not 79 distinct vertices.')
    require(sum(len(r['words'])-1 for r in rows) == 64, 'Wrong aggregate route length.')
    require(max(len(r['words'])-1 for r in rows) == 7, 'Wrong maximum route length.')
    require(sum((r['root'] ^ r['target']).bit_count() for r in rows) == 62, 'Wrong Hamming sum.')
    primes = [x for x in range(2,16) if all(x % d for d in range(2,x))]
    require(len(rows) == 15 and {(r['p'],r['q']) for r in rows} ==
            {(p,q) for p in primes for q in primes if q < p}, 'Incomplete prime-pair domain.')
    transition = {}
    for r in rows:
        p,q,words = r['p'],r['q'],r['words']
        require(words[0] == r['root'] == p*q, f'Wrong root for {(p,q)}.')
        require(words[-1] == r['target'] == 16*p+(14 if q == 2 else q-1), f'Wrong terminal for {(p,q)}.')
        require(all(0 <= x < 256 for x in words), f'Word outside eight bits for {(p,q)}.')
        require(all((x ^ y).bit_count() == 1 for x,y in zip(words,words[1:])), f'Nonedge for {(p,q)}.')
        transition.update(zip(words,words[1:]))
        text = f'{p}&{q}&{len(words)-1}&$' + r'\to'.join(map(str,words)) + '$' + r'\\'
        require(text in source, f'Route table mismatch for {(p,q)}.')
    for r in rows:
        z = r['root']
        for _ in range(7):
            z = transition.get(z,z)
        require((z//16,2 if z%16 == 14 else z%16+1) == (r['p'],r['q']), 'Decoder failed.')

    benchmark_path = ARTIFACTS/'arithmetic/kernel_benchmark.json'
    benchmark = load(benchmark_path)
    require(sha(HERE/'kernel_benchmark.py') == benchmark['source_sha256'], 'Benchmark source hash differs.')
    require(benchmark['total_cases'] == 832 and benchmark['all_verified'], 'Unexpected benchmark status.')
    require(len(benchmark['rows']) == 13 and
            sum(r['checked_update_invariants'] for r in benchmark['rows']) == 5824,
            'Unexpected benchmark coverage.')
    for r in benchmark['rows']:
        require(r['all_verified'] and r['samples'] == 64 and r['precomputed_factor_records'] == 0,
                'Unexpected benchmark row status.')
        text = (f"{r['precision_bits']}&{r['updates_per_evaluation']}&"
                f"{r['online_median_ns']/1000:.3f}&{r['peak_traced_evaluation_bytes']}" + r'\\')
        require(text in source, f"Benchmark table mismatch at {r['precision_bits']} bits.")

    bounds_path = ARTIFACTS/'scaling/scaling_bounds.json'
    bounds = load(bounds_path)
    require(sha(HERE/'scaling_bounds.py') == bounds['source_sha256'], 'Bounds source hash differs.')
    require(len(bounds['rows']) == 12, 'Unexpected count-table coverage.')
    for r in bounds['rows']:
        w,n = r['word_bits'],r['factor_cap_bits']
        require(w == 2*n and w == 2**r['newton_updates_from_one_bit'], 'Inconsistent width convention.')
        if 'exact_pair_count' in r:
            limit = 2**n
            require(limit <= 65536, 'Exact sieve exceeds the documented toy range.')
            sieve = bytearray(b'\1') * (limit+1)
            sieve[:2] = b'\0\0'
            for d in range(2,isqrt(limit)+1):
                if sieve[d]:
                    sieve[d*d::d] = b'\0' * (((limit-d*d)//d)+1)
            count = sum(sieve)
            require(count == r['exact_prime_count'] and count*(count-1)//2 == r['exact_pair_count'],
                    f'Exact count mismatch at {w} word bits.')
            suffix = '$' + format(r['exact_pair_count'],',').replace(',','{,}') + '$ (exact)'
        else:
            floor = (10*2**n)//(7*n)
            lower = floor*(floor+1)//2
            exponent = r['pair_lower_bound_at_least_power_of_two']
            require(lower == int(r['pair_lower_bound']) and 2**exponent <= lower < 2**(exponent+1),
                    f'Integer lower-bound mismatch at {w} word bits.')
            suffix = r'$\ge 2^{' + str(exponent) + '}$'
        require(f"{w}&{n}&{r['newton_updates_from_one_bit']}&{suffix}" + r'\\' in source,
                f'Count table mismatch at {w} word bits.')

    lean_path = ARTIFACTS/'lean-verification.json'
    lean = load(lean_path)
    require(sha(lean_path) == review['integrated_lean_receipt_sha256'], 'Integrated Lean receipt differs from review.')
    require(lean['public_theorem_count'] == lean['public_axiom_audit_count'] == 196, 'Wrong theorem audit count.')
    require(lean['all_compiled'] and lean['clean_source_build'] and lean['no_unproved_placeholders'],
            'Incomplete integrated Lean verification.')
    require(lean['source_warning_count'] == 0 and lean['lake_build']['exit_code'] == 0,
            'Integrated build has warnings or failed.')
    require(set(lean['axiom_dependencies']) == {'propext','Classical.choice','Quot.sound'},
            'Unexpected axiom dependencies.')
    require(len(lean['reused_dependency_modules']) == 13, 'Wrong reused-module count.')
    require(len([m for m in lean['modules'] if m['public_theorems']]) == 13, 'Wrong new theorem-module count.')
    names = [name for m in lean['modules'] for name in m['public_theorems']]
    require(len(names) == len(set(names)) == 196, 'Public-theorem inventory is inconsistent.')
    for m in lean['modules'] + lean['reused_dependency_modules']:
        require(sha(RSA/m['source_path']) == m['source_sha256'], f"Source hash mismatch: {m['module']}.")
        require(m['exit_code'] == m['warning_count'] == 0, f"Build issue: {m['module']}.")
    require(any(m['module'] == 'BlockFormula' for m in lean['modules']), 'BlockFormula is missing.')

    info = subprocess.check_output(['pdfinfo',str(pdf_path)],text=True)
    metadata = {k.strip():v.strip() for line in info.splitlines() if ':' in line for k,v in [line.split(':',1)]}
    require(metadata['Title'] == review['title'], 'Unexpected PDF title.')
    require(metadata['Author'] == review['public_byline'] == 'Dom the Developer', 'Unexpected PDF author.')
    require(int(metadata['Pages']) == review['page_count'] == 12, 'Unexpected PDF page count.')
    pdf_text = subprocess.check_output(['pdftotext',str(pdf_path),'-'],text=True)
    require(bool(pdf_text.strip()), 'PDF text extraction is empty.')

    current_sources = {'routes':sha(witness_path),'benchmark':sha(benchmark_path),'explicit_bounds':sha(bounds_path)}
    for key in ('routes','benchmark'):
        require(current_sources[key] == review['source_receipts'][key], f'{key} receipt differs from the reviewed artifact.')
    receipt = {
        'title':review['title'], 'public_byline':'Dom the Developer',
        'verification_kind':'Published paper data and frozen-review hash checks',
        'paper_tex_sha256':sha(tex_path), 'paper_pdf_sha256':sha(pdf_path),
        'verifier_sha256':sha(Path(__file__)), 'frozen_visual_review_receipt_sha256':sha(review_path),
        'frozen_visual_review_hashes_match':True,
        'visual_inspection_performed_by_this_script':False,
        'visual_review_provenance':'Existing paper-verification.json; this run checks its file hashes and recorded page coverage without performing or claiming a new visual inspection.',
        'standalone_tex':True, 'pdf_metadata_checked':True, 'page_count':12,
        'extracted_word_count':len(pdf_text.split()),
        'route_appendix_matches_published_witness':True, 'bounded_route_decoder_independently_checked':True,
        'route_pairs':15, 'route_edges':64, 'route_words':79, 'max_route_edges':7,
        'benchmark_table_matches_published_receipt':True, 'benchmark_cases':832, 'stage_invariants':5824,
        'benchmark_rerun_by_this_script':False,
        'count_table_independently_recomputed':True,
        'integrated_lean_receipt_sha256':sha(lean_path), 'all_integrated_source_hashes_match_receipt':True,
        'lean_recompiled_by_this_script':False, 'new_public_theorems':196,
        'new_theorem_modules':13, 'reused_modules':13,
        'published_source_receipts':current_sources,
        'frozen_review_source_receipts':review['source_receipts'],
        'source_receipt_hash_changed_since_review':{k:v != review['source_receipts'][k] for k,v in current_sources.items()},
        'explicit_bounds_provenance':'The published bounds artifact records the portable source hash. Its numerical rows are independently recomputed and compared with the frozen paper; equality to the draft-stage artifact hash is not assumed.',
        'scope':'Supplied-operand modular arithmetic, actual ANF degree, bounded autonomous routing, and explicit-table costs. No uniform polynomial-time factor selector is claimed.'
    }
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({k:receipt[k] for k in ('verification_kind','paper_tex_sha256','paper_pdf_sha256','page_count','new_public_theorems','visual_inspection_performed_by_this_script')},indent=2))
    print(f'Receipt: {args.output}')


if __name__ == '__main__':
    main()
