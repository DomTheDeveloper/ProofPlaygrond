#!/usr/bin/env python3
"""Check the frozen Euclidean-descent paper against published artifacts.

Python 3.10+ and Poppler (pdfinfo, pdftotext) are required. When installed in
code/reverse-route-blocks, defaults are repository-relative. --rsa,
--paper-dir, --review, and --output allow a separate manuscript staging area.
This checks an existing visual-review receipt. It does not render or claim
a new visual inspection, rerun benchmarks, recover factors, or compile Lean.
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


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path):
    return json.loads(path.read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rsa', type=Path, default=HERE.parents[1])
    parser.add_argument('--paper-dir', type=Path)
    parser.add_argument('--review', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    rsa = args.rsa.resolve()
    code = rsa/'code/reverse-route-blocks'
    artifacts = rsa/'artifacts/reverse-route-blocks'
    paper = args.paper_dir or rsa/'papers/reverse-route-blocks'
    review_path = args.review or artifacts/'paper-verification.json'
    output = args.output or artifacts/'paper-data-verification.json'
    require(output.resolve() not in {review_path.resolve(), (paper/'paper.tex').resolve(),
            (paper/'paper.pdf').resolve()}, 'Output would replace a frozen input.')
    for tool in ('pdfinfo','pdftotext'):
        require(shutil.which(tool) is not None, f'Install Poppler: {tool} is required.')
    review = load(review_path)
    tex, pdf = paper/'paper.tex', paper/'paper.pdf'
    require(sha(tex) == review['paper_tex_sha256'], 'TeX differs from the reviewed source.')
    require(sha(pdf) == review['paper_pdf_sha256'], 'PDF differs from the reviewed document.')
    require(review['all_pages_visually_inspected'] and review['two_pass_compile_clean']
            and not review['tex_warnings'], 'Frozen review is incomplete.')
    require([p['page'] for p in review['rendered_pages']] == list(range(1,12)),
            'Frozen review does not cover the 11 pages.')
    source = tex.read_text()
    require(r'\author{Dom the Developer}' in source, 'Unexpected author.')
    require(not re.search(r'\\(?:input|include|includegraphics)\s*[\[{]',source), 'TeX is not standalone.')
    require(not re.search(r'\b(?:TODO|TBD|PLACEHOLDER)\b',source), 'Manuscript placeholder remains.')

    data = {}
    for name,digest in review['published_source_receipts'].items():
        path = artifacts/name
        require(sha(path) == digest, f'Published receipt differs: {name}.')
        data[name] = load(path)
    count = data['counting/affine-count-audit.json']
    minimum = data['counting/affine-minimum-audit.json']
    comparison = data['counting/witness-method-comparison.json']
    moments = data['moments/floor-moments-audit.json']
    toy = data['toy/n-only-box-audit.json']
    geometry = data['geometry/scan-geometry-results.json']
    lean = data['lean-verification.json']
    source_links = [
        ('affine_count.py',count['source_sha256']),
        ('audit_affine_count.py',count['audit_source_sha256']),
        ('affine_minimum.py',minimum['source_sha256']),
        ('audit_affine_minimum.py',minimum['audit_source_sha256']),
        ('affine_count.py',minimum['counter_source_sha256']),
        ('affine_minimum.py',comparison['direct_source_sha256']),
        ('compare_witness_methods.py',comparison['comparison_source_sha256']),
        ('floor_moments.py',moments['source_sha256']),
        ('audit_floor_moments.py',moments['verifier_sha256']),
        ('audit_n_only_boxes.py',toy['source_sha256']),
        ('verify_scan_geometry.py',geometry['source_sha256'])]
    for name,digest in source_links:
        require(sha(code/name) == digest, f'Code hash mismatch: {name}.')
    require(count['small']['all_verified'] and count['large']['all_verified'] and
            minimum['small']['all_verified'] and minimum['large']['all_verified'], 'An arithmetic audit failed.')
    require(count['large']['total_cases'] == 96 and minimum['large']['total_cases'] == 192,
            'Unexpected large-query case counts.')
    rectangles = lambda maximum: sum(m*m*((m+1)*(m+2)//2)**2 for m in range(1,maximum+1))
    require(rectangles(8) == count['small']['exhaustive_rectangle_cases'] ==
            minimum['small']['rectangle_cases'] == 237006, 'Small rectangle count mismatch.')
    require(rectangles(7) == moments['complete_rectangle_cases'] == 107406, 'Moment rectangle count mismatch.')
    require(moments['all_verified'] and moments['exhaustive_signed_floor_cases'] == 82500
            and moments['singleton_recoveries'] == 21108 and moments['large_cases'] == 28
            and moments['large_checks'] == 112, 'Unexpected moment audit coverage.')
    last_count = count['large']['rows'][-1]
    last_minimum = minimum['large']['rows'][-1]
    last_moments = moments['rows'][-1]
    for value in (last_count['count_median_ns']/1e6,last_minimum['witness_median_ns']/1e6,
                  last_moments['unique_extraction_median_ms']):
        require(f'{value:.3f}' in source, 'Large-query median missing from manuscript.')

    require(comparison['all_verified'] and len(comparison['rows']) == 12, 'Incomplete matched comparison.')
    require(comparison['archived_bisection_receipt_sha256'] == sha(artifacts/'counting/affine-count-audit.json'),
            'Matched comparison refers to a different bisection receipt.')
    for r in comparison['rows']:
        require(r['exactly_same_witness'] and r['repetitions'] == 7, 'Matched witness check failed.')
        if r['modulus_exponent_bits'] >= 256:
            row = (f"{r['modulus_exponent_bits']}&{r['bisection_work']['bisection_steps']:,}&"
                   f"{r['bisection_work']['euclidean_rounds']:,}&{r['direct_work']['modulus_descents']:,}&"
                   f"{r['archived_bisection_ns']/1e9:.3f}&{r['direct_median_ns']/1e6:.3f}" + r'\\')
            require(row in source, 'Matched comparison table differs from the receipt.')

    sieve = bytearray(b'\1')*1024
    sieve[:2] = b'\0\0'
    for d in range(2,isqrt(1023)+1):
        if sieve[d]:
            sieve[d*d::d] = b'\0'*((1023-d*d)//d+1)
    total = 0
    require(toy['all_verified'] and len(toy['rows']) == 8, 'Incomplete toy audit.')
    for r in toy['rows']:
        n = r['factor_bits']
        primes = sum(sieve[2**(n-1):2**n])
        pairs = primes*(primes-1)//2
        require(r['cases'] == pairs and r['prefix_capacity'] == 2**((n+1)//2-1), 'Toy domain count mismatch.')
        require(r['all_recovered_from_N_only'], 'A toy audit row failed.')
        total += pairs
        row = (f"{n}&{pairs:,}&{r['prefix_capacity']}&{r['box_search_median_us']:.3f}&"
               f"{r['trial_median_us']:.3f}" + r'\\')
        require(row in source, 'Toy timing table differs from the receipt.')
    require(total == toy['N_only_recoveries'] == 4042, 'Wrong complete toy-domain total.')
    require(geometry['all_verified'] and geometry['checked_cases'] == 1885110, 'Geometry control failed.')
    require(geometry['terminal_cases']+geometry['nonterminal_cases'] == geometry['checked_cases'],
            'Geometry case accounting differs.')
    for r in geometry['synthetic_prime_families']:
        require(r['p']*r['q'] == r['N'], 'Prime-family product mismatch.')
        predicted = (isqrt(r['N'])-r['q'])//r['grid_step']
        require(predicted == r['measured_nonterminal_steps'] == r['exact_predicted_steps'] and
                predicted >= 2**(r['prefix_bits']-4), 'Scan-family formula mismatch.')
    require(211*131 == 27641 and 179*163 == 29177 and 29177-27641 == 6*16**2,
            'Counterexample arithmetic mismatch.')
    for prime in (211,131,179,163):
        require(all(prime%d for d in range(2,isqrt(prime)+1)), 'Counterexample primality failed.')
    require([(u,(5-u)%16) for u in range(11,12) if 8 <= (5-u)%16 < 11] == [(11,10)],
            'Counterexample box is not the claimed singleton.')

    require(lean['public_theorem_count'] == lean['public_axiom_audit_count'] == 43,
            'Wrong Lean theorem audit count.')
    require(lean['all_compiled'] and lean['clean_source_build'] and lean['no_unproved_placeholders']
            and lean['source_warning_count'] == 0 and lean['lake_build']['exit_code'] == 0,
            'Integrated Lean verification is incomplete.')
    require(set(lean['axiom_dependencies']) == {'propext','Classical.choice','Quot.sound'},
            'Unexpected axiom dependency.')
    declarations = [t for m in lean['modules'] for t in m['public_theorems']]
    require(len(declarations) == len(set(declarations)) == 43, 'Lean inventory mismatch.')
    for m in lean['modules']+lean['reused_dependency_modules']:
        require(sha(rsa/m['source_path']) == m['source_sha256'], f"Lean source changed: {m['module']}.")
        require(m['exit_code'] == m['warning_count'] == 0, f"Lean build issue: {m['module']}.")
    expected = {'AffineCount':12,'AffineMoments':5,'ProductWindows':7,'BlockRectangles':8,'ScanGeometry':11}
    for m in lean['modules']:
        if m['module'] in expected:
            count_theorems = expected[m['module']]
            require(len(m['public_theorems']) == count_theorems, 'Module theorem count mismatch.')
            require(r'\code{' + m['module'] + '}&' + str(count_theorems) + '&' in source,
                    'Formal-scope table differs from integrated receipt.')
    info = subprocess.check_output(['pdfinfo',str(pdf)],text=True)
    metadata = {k.strip():v.strip() for line in info.splitlines() if ':' in line for k,v in [line.split(':',1)]}
    require(metadata['Title'] == review['title'] and metadata['Author'] == 'Dom the Developer',
            'PDF title or author mismatch.')
    require(int(metadata['Pages']) == review['page_count'] == 11, 'Wrong PDF page count.')
    text = subprocess.check_output(['pdftotext',str(pdf),'-'],text=True)
    require(bool(text.strip()), 'PDF text extraction is empty.')
    receipt = {
        'title':review['title'], 'public_byline':'Dom the Developer',
        'verification_kind':'Frozen paper hashes, published data tables, arithmetic controls, and source receipts',
        'paper_tex_sha256':sha(tex), 'paper_pdf_sha256':sha(pdf),
        'verifier_sha256':sha(Path(__file__)), 'frozen_visual_review_receipt_sha256':sha(review_path),
        'frozen_visual_review_hashes_match':True,
        'visual_inspection_performed_by_this_script':False,
        'visual_review_provenance':'The existing paper-verification.json records visual inspection. This script checks its file hashes and page coverage without performing or claiming a new inspection.',
        'standalone_tex':True, 'pdf_metadata_checked':True, 'page_count':11,
        'extracted_word_count':len(text.split()),
        'matched_comparison_table_checked':True, 'final_toy_table_checked':True,
        'large_query_medians_checked':True, 'published_code_hashes_match_receipts':True,
        'toy_domain_cardinality_independently_recomputed':4042,
        'small_rectangle_domain_counts_independently_recomputed':{'through_modulus_8':237006,'through_modulus_7':107406},
        'scan_family_step_counts_independently_checked':True, 'prime_box_counterexample_independently_checked':True,
        'all_integrated_lean_source_hashes_match_receipt':True, 'new_public_theorems':43,
        'benchmarks_rerun':False, 'toy_factor_recovery_rerun':False, 'lean_recompiled':False,
        'published_source_receipts':review['published_source_receipts'],
        'scope':'Written polynomial local-query algorithms, 43 formal specification and geometry theorems, and bounded N-only controls. No cryptographic-scale recovery or global polynomial selector is claimed.'
    }
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({k:receipt[k] for k in ('paper_tex_sha256','paper_pdf_sha256','page_count','new_public_theorems','visual_inspection_performed_by_this_script')},indent=2))
    print(f'Receipt: {output}')


if __name__ == '__main__':
    main()
