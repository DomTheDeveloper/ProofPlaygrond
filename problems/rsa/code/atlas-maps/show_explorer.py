import json, sys
d = json.load(open(sys.argv[1]))
for R in ("spectrum_R=2", "spectrum_R=9/8", "spectrum_R=9"):
    sp = d.get(R)
    if not sp:
        continue
    print(f"=== {R} ===")
    print("  max constant floor:", sp["max_constant_floor"],
          "| all 0..max realized:", sp["all_floors_0..max_realized"],
          "| max+1 impossible:", sp["floor_max+1_impossible"])
    w = sp["rational_witnesses_(a,b,c)_for_((a p + b q)/c)^2/pq"]
    items = sorted(w.items(), key=lambda kv: int(kv[0]))
    line = "  witnesses (floor: a,b,c): " + ", ".join(f"{k}:({v[0]},{v[1]},{v[2]})" for k, v in items)
    print(line[:1400])
print("\n=== example / cube forms ===")
for r in d["example_forms"]:
    print(f"  {r['form']}")
    print(f"      homog degree {r['homog_degree']}, band [{r['min_over_band']}, {r['max_over_band']}], "
          f"constant_floor={r['constant_floor']}")
    print(f"      -> {r['atlas_verdict']}")
print("\n=== atlas summary ===")
print(json.dumps(d["atlas_summary"], indent=1))
