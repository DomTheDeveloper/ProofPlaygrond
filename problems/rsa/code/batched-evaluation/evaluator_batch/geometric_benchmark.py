"""Matched algebra-only evaluation benchmark; no factor search."""
from pathlib import Path
import gc, hashlib, json, platform, random, statistics, sys, time, tracemalloc
from batch_kernel import OperationCounts, PolynomialKernel
from geometric_batch import GeometricCounts, geometric_values

HERE=Path(__file__).resolve().parent
N=692150930777
BASE=2

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def horner(n, coefficients, base, count):
    kernel=PolynomialKernel(n)
    poly=[value % n for value in coefficients]
    point=1
    output=[]
    for j in range(count):
        value=0
        for coefficient in reversed(poly):
            value=(value*point+coefficient) % n
        output.append(value)
        point=point*base % n
    return output

def generic(n, coefficients, base, count):
    kernel=PolynomialKernel(n)
    points=[]
    point=1
    for j in range(count):
        points.append(point)
        point=point*base % n
    return kernel.multipoint(coefficients,points)

METHODS={"geometric_convolution":geometric_values,"generic_tree":generic,"horner":horner}

def run():
    hashes={name:digest(HERE/name) for name in ("batch_kernel.py","geometric_batch.py","geometric_benchmark.py","geometric_experiment_plan.json")}
    rng=random.Random(20261202)
    cases=[]
    for degree in (16,32,64,128,256,512,1024):
        for index in range(4):
            poly=[rng.randrange(N) for _ in range(degree)]+[rng.randrange(1,N)]
            cases.append({"degree":degree,"index":index,"coefficients":poly})
    ordered=list(cases)
    rng.shuffle(ordered)
    rows=[]
    names=list(METHODS)
    enabled=gc.isenabled()
    gc.disable()
    try:
        for case in ordered:
            degree,poly=case["degree"],case["coefficients"]
            expected=horner(N,poly,BASE,degree)
            for name in names:
                assert METHODS[name](N,poly,BASE,degree)==expected
            times={name:[] for name in names}
            for repetition in range(5):
                order=list(names)
                rng.shuffle(order)
                for name in order:
                    begin=time.perf_counter_ns()
                    result=METHODS[name](N,poly,BASE,degree)
                    elapsed=time.perf_counter_ns()-begin
                    assert result==expected
                    times[name].append(elapsed)
                    del result
            rows.append({"degree":degree,"index":case["index"],"coefficients":poly,"times_ns":times,
                         "median_ns":{name:statistics.median(times[name]) for name in names}})
    finally:
        if enabled:gc.enable()
    rows.sort(key=lambda x:(x["degree"],x["index"]))
    cohorts=[]
    for degree in (16,32,64,128,256,512,1024):
        subset=[row for row in rows if row["degree"]==degree]
        times={name:statistics.median(row["median_ns"][name] for row in subset)/1e6 for name in names}
        ratios={name:times[name]/times["geometric_convolution"] for name in names[1:]}
        wins={name:sum(row["median_ns"]["geometric_convolution"]<row["median_ns"][name] for row in subset) for name in names[1:]}
        cohorts.append({"degree":degree,"points":degree,"cases":4,"median_ms":times,
                        "control_over_convolution":ratios,"convolution_wins":wins})
    sample=next(row for row in rows if row["degree"]==1024)
    kernel_counts,geo_counts=OperationCounts(),GeometricCounts()
    result=geometric_values(N,sample["coefficients"],BASE,1024,stats=geo_counts,kernel_stats=kernel_counts)
    assert result==horner(N,sample["coefficients"],BASE,1024)
    assert kernel_counts.packed_integer_products==1
    memory={}
    for name,function in METHODS.items():
        gc.collect()
        tracemalloc.start()
        try:
            result=function(N,sample["coefficients"],BASE,1024)
            current,peak=tracemalloc.get_traced_memory()
        finally:
            tracemalloc.stop()
        assert result==horner(N,sample["coefficients"],BASE,1024)
        memory[name]={"current_bytes":current,"peak_bytes":peak}
        del result
    for name,value in hashes.items():assert digest(HERE/name)==value
    return {"status":"completed_and_verified","task":"algebra-only geometric evaluation",
            "modulus":N,"base":BASE,"python":sys.version,"platform":platform.platform(),
            "seed":20261202,"repeats":5,"cohorts":cohorts,"cases":rows,
            "source_sha256":hashes,"sample_kernel_counts":kernel_counts.to_dict(),
            "sample_geometric_counts":geo_counts.to_dict(),"sample_degree":1024,"memory":memory,
            "interpretation":"All fresh evaluation setup is timed. Input-polynomial construction is outside this algebra task; these are not whole-factoring speedups. Output construction is timed; external validation and subsequent output disposal are not. Tracemalloc measures Python allocations, not process RSS."}

if __name__=="__main__":
    report=run()
    (HERE/"geometric_benchmark.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({k:report[k] for k in ("status","cohorts","sample_kernel_counts","sample_geometric_counts","memory")},indent=2))
