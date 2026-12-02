import Reverse.SentinelLowerBounds
import Reverse.SentinelEncoding
/-!
# A complete 318-edge five-bit decoder and six-sentinel class optimum

Author: Dom the Developer

This explicit finite table has no runtime input except the current word.
Its construction does not establish uniform all-width efficient synthesis.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ReverseRoutePacking.Sentinel

open ReverseRoutes

/-- Bridge the finite trial predicate to the ordinary divisor definition. -/
theorem trial_to_prime (p : Nat) (hp : TrialPrime p) : BitRouteCore.IsPrime p := by
  refine ⟨by have := hp.1; omega, ?_⟩
  intro d hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  by_cases he : d = p
  · exact Or.inr he
  have hpos : 0 < p := by have := hp.1; omega
  have hdp := Nat.le_of_dvd hpos hd
  have hdpos := Nat.pos_of_dvd_of_pos hd hpos
  have hsmall : d < p := by omega
  have htrial := hp.2 ⟨d, hsmall⟩ (show 2 ≤ d from by omega)
  exact False.elim (htrial (Nat.mod_eq_zero_of_dvd hd))

theorem admissible_prime_classification (c : Fin 32) :
    (c.val % 2 = 0 ∧ ¬ BitRouteCore.IsPrime (c.val+1)) ↔
      c.val ∈ admissibleConstants := by
  constructor
  · intro ⟨he, hn⟩
    exact (admissible_classification c).mp ⟨he, fun ht => hn (trial_to_prime _ ht)⟩
  · intro hc
    obtain ⟨he, hn⟩ := (admissible_classification c).mpr hc
    exact ⟨he, fun hp => hn (ReverseSentinel.prime_to_trial _ hp)⟩

def paths26 (r : SmallRoute) : List Nat :=
  match r.p, r.q with
  | 3, 2 => [6,2,66,74,106,122]
  | 5, 2 => [10,138,154,186]
  | 7, 2 => [14,30,158,190,254,250]
  | 11, 2 => [22,18,82,90,346,378]
  | 13, 2 => [26,282,410,442]
  | 17, 2 => [34,50,562,570]
  | 19, 2 => [38,102,98,114,626,634]
  | 23, 2 => [46,558,686,682,698,762]
  | 29, 2 => [58,314,826,954]
  | 31, 2 => [62,574,638,894,1022,1018]
  | 5, 3 => [15,7,135,167,163,162]
  | 7, 3 => [21,149,148,144,176,178,242,226]
  | 11, 3 => [33,289,288,290,354]
  | 13, 3 => [39,295,423,419,418]
  | 17, 3 => [51,563,547,546]
  | 19, 3 => [57,569,571,555,619,611,610]
  | 23, 3 => [69,71,199,198,710,706,738]
  | 29, 3 => [87,343,855,839,871,867,803,931,930]
  | 31, 3 => [93,349,333,325,453,455,451,450,482,994]
  | 7, 5 => [35,99,97,96,100,228]
  | 11, 5 => [55,53,37,293,357,356]
  | 13, 5 => [65,193,449,481,485,421,420]
  | 17, 5 => [85,84,20,4,516,548]
  | 19, 5 => [95,79,78,70,68,580,612]
  | 23, 5 => [115,113,117,245,229,741,740]
  | 29, 5 => [145,401,405,917,901,933,932]
  | 31, 5 => [155,219,251,235,227,225,224,480,484,996]
  | 11, 7 => [77,109,111,110,366,358]
  | 13, 7 => [91,347,379,371,499,483,487,486,422]
  | 17, 7 => [119,118,54,566,550]
  | 19, 7 => [133,197,709,711,583,582,614]
  | 23, 7 => [161,673,737,739,743,742]
  | 29, 7 => [203,139,131,130,134,166,678,934]
  | 31, 7 => [217,201,205,717,749,1005,1007,999,998]
  | 13, 11 => [143,142,174,430,426]
  | 17, 11 => [187,171,43,42,554]
  | 19, 11 => [209,81,89,601,633,617,616,618]
  | 23, 11 => [253,237,233,232,234,746]
  | 29, 11 => [319,315,443,427,939,938]
  | 31, 11 => [341,337,321,329,361,489,488,490,1002]
  | 17, 13 => [221,733,669,701,573,557,556]
  | 19, 13 => [247,231,103,615,623,621,620]
  | 23, 13 => [299,303,431,495,494,1006,750,748]
  | 29, 13 => [377,381,509,508,444,428,940]
  | 31, 13 => [403,402,386,394,398,396,460,972,1004]
  | 19, 17 => [323,835,833,577,609,608,624]
  | 23, 17 => [391,390,388,452,964,960,704,736,752]
  | 29, 17 => [493,429,445,957,956,952,944]
  | 31, 17 => [527,543,575,831,829,825,953,1017,1016,1008]
  | 23, 19 => [437,433,177,241,243,755,754]
  | 29, 19 => [551,679,675,674,690,946]
  | 31, 19 => [589,591,587,715,731,987,979,1011,1010]
  | 29, 23 => [667,699,703,959,951,950]
  | 31, 23 => [713,712,716,732,764,756,758,1014]
  | 31, 29 => [899,903,911,909,925,989,1021,1020]
  | _, _ => []

/-- One current-word transition; all unlisted words are fixed. -/
def next26 : Nat → Nat
  | 6 => 2
  | 2 => 66
  | 66 => 74
  | 74 => 106
  | 106 => 122
  | 10 => 138
  | 138 => 154
  | 154 => 186
  | 14 => 30
  | 30 => 158
  | 158 => 190
  | 190 => 254
  | 254 => 250
  | 22 => 18
  | 18 => 82
  | 82 => 90
  | 90 => 346
  | 346 => 378
  | 26 => 282
  | 282 => 410
  | 410 => 442
  | 34 => 50
  | 50 => 562
  | 562 => 570
  | 38 => 102
  | 102 => 98
  | 98 => 114
  | 114 => 626
  | 626 => 634
  | 46 => 558
  | 558 => 686
  | 686 => 682
  | 682 => 698
  | 698 => 762
  | 58 => 314
  | 314 => 826
  | 826 => 954
  | 62 => 574
  | 574 => 638
  | 638 => 894
  | 894 => 1022
  | 1022 => 1018
  | 15 => 7
  | 7 => 135
  | 135 => 167
  | 167 => 163
  | 163 => 162
  | 21 => 149
  | 149 => 148
  | 148 => 144
  | 144 => 176
  | 176 => 178
  | 178 => 242
  | 242 => 226
  | 33 => 289
  | 289 => 288
  | 288 => 290
  | 290 => 354
  | 39 => 295
  | 295 => 423
  | 423 => 419
  | 419 => 418
  | 51 => 563
  | 563 => 547
  | 547 => 546
  | 57 => 569
  | 569 => 571
  | 571 => 555
  | 555 => 619
  | 619 => 611
  | 611 => 610
  | 69 => 71
  | 71 => 199
  | 199 => 198
  | 198 => 710
  | 710 => 706
  | 706 => 738
  | 87 => 343
  | 343 => 855
  | 855 => 839
  | 839 => 871
  | 871 => 867
  | 867 => 803
  | 803 => 931
  | 931 => 930
  | 93 => 349
  | 349 => 333
  | 333 => 325
  | 325 => 453
  | 453 => 455
  | 455 => 451
  | 451 => 450
  | 450 => 482
  | 482 => 994
  | 35 => 99
  | 99 => 97
  | 97 => 96
  | 96 => 100
  | 100 => 228
  | 55 => 53
  | 53 => 37
  | 37 => 293
  | 293 => 357
  | 357 => 356
  | 65 => 193
  | 193 => 449
  | 449 => 481
  | 481 => 485
  | 485 => 421
  | 421 => 420
  | 85 => 84
  | 84 => 20
  | 20 => 4
  | 4 => 516
  | 516 => 548
  | 95 => 79
  | 79 => 78
  | 78 => 70
  | 70 => 68
  | 68 => 580
  | 580 => 612
  | 115 => 113
  | 113 => 117
  | 117 => 245
  | 245 => 229
  | 229 => 741
  | 741 => 740
  | 145 => 401
  | 401 => 405
  | 405 => 917
  | 917 => 901
  | 901 => 933
  | 933 => 932
  | 155 => 219
  | 219 => 251
  | 251 => 235
  | 235 => 227
  | 227 => 225
  | 225 => 224
  | 224 => 480
  | 480 => 484
  | 484 => 996
  | 77 => 109
  | 109 => 111
  | 111 => 110
  | 110 => 366
  | 366 => 358
  | 91 => 347
  | 347 => 379
  | 379 => 371
  | 371 => 499
  | 499 => 483
  | 483 => 487
  | 487 => 486
  | 486 => 422
  | 119 => 118
  | 118 => 54
  | 54 => 566
  | 566 => 550
  | 133 => 197
  | 197 => 709
  | 709 => 711
  | 711 => 583
  | 583 => 582
  | 582 => 614
  | 161 => 673
  | 673 => 737
  | 737 => 739
  | 739 => 743
  | 743 => 742
  | 203 => 139
  | 139 => 131
  | 131 => 130
  | 130 => 134
  | 134 => 166
  | 166 => 678
  | 678 => 934
  | 217 => 201
  | 201 => 205
  | 205 => 717
  | 717 => 749
  | 749 => 1005
  | 1005 => 1007
  | 1007 => 999
  | 999 => 998
  | 143 => 142
  | 142 => 174
  | 174 => 430
  | 430 => 426
  | 187 => 171
  | 171 => 43
  | 43 => 42
  | 42 => 554
  | 209 => 81
  | 81 => 89
  | 89 => 601
  | 601 => 633
  | 633 => 617
  | 617 => 616
  | 616 => 618
  | 253 => 237
  | 237 => 233
  | 233 => 232
  | 232 => 234
  | 234 => 746
  | 319 => 315
  | 315 => 443
  | 443 => 427
  | 427 => 939
  | 939 => 938
  | 341 => 337
  | 337 => 321
  | 321 => 329
  | 329 => 361
  | 361 => 489
  | 489 => 488
  | 488 => 490
  | 490 => 1002
  | 221 => 733
  | 733 => 669
  | 669 => 701
  | 701 => 573
  | 573 => 557
  | 557 => 556
  | 247 => 231
  | 231 => 103
  | 103 => 615
  | 615 => 623
  | 623 => 621
  | 621 => 620
  | 299 => 303
  | 303 => 431
  | 431 => 495
  | 495 => 494
  | 494 => 1006
  | 1006 => 750
  | 750 => 748
  | 377 => 381
  | 381 => 509
  | 509 => 508
  | 508 => 444
  | 444 => 428
  | 428 => 940
  | 403 => 402
  | 402 => 386
  | 386 => 394
  | 394 => 398
  | 398 => 396
  | 396 => 460
  | 460 => 972
  | 972 => 1004
  | 323 => 835
  | 835 => 833
  | 833 => 577
  | 577 => 609
  | 609 => 608
  | 608 => 624
  | 391 => 390
  | 390 => 388
  | 388 => 452
  | 452 => 964
  | 964 => 960
  | 960 => 704
  | 704 => 736
  | 736 => 752
  | 493 => 429
  | 429 => 445
  | 445 => 957
  | 957 => 956
  | 956 => 952
  | 952 => 944
  | 527 => 543
  | 543 => 575
  | 575 => 831
  | 831 => 829
  | 829 => 825
  | 825 => 953
  | 953 => 1017
  | 1017 => 1016
  | 1016 => 1008
  | 437 => 433
  | 433 => 177
  | 177 => 241
  | 241 => 243
  | 243 => 755
  | 755 => 754
  | 551 => 679
  | 679 => 675
  | 675 => 674
  | 674 => 690
  | 690 => 946
  | 589 => 591
  | 591 => 587
  | 587 => 715
  | 715 => 731
  | 731 => 987
  | 987 => 979
  | 979 => 1011
  | 1011 => 1010
  | 667 => 699
  | 699 => 703
  | 703 => 959
  | 959 => 951
  | 951 => 950
  | 713 => 712
  | 712 => 716
  | 716 => 732
  | 732 => 764
  | 764 => 756
  | 756 => 758
  | 758 => 1014
  | 899 => 903
  | 903 => 911
  | 911 => 909
  | 909 => 925
  | 925 => 989
  | 989 => 1021
  | 1021 => 1020
  | w => w

def Valid26 (r : SmallRoute) : Prop :=
  TrialPrime r.p ∧ TrialPrime r.q ∧ r.q < r.p ∧ r.p < 32 ∧
  (paths26 r).head? = some (r.p*r.q) ∧
  (paths26 r).getLast? = some (endpoint 26 r.p r.q) ∧
  (∀ w ∈ paths26 r, w < 1024) ∧
  ReverseRoutePacking.oneBitSteps 10 (paths26 r) = true ∧
  followsNext next26 (paths26 r) = true

instance (r : SmallRoute) : Decidable (Valid26 r) := by
  unfold Valid26
  infer_instance

theorem paths26_verified : ∀ r ∈ separatedFiveRoutes, Valid26 r := by decide

theorem vertices26_disjoint : (separatedFiveRoutes.flatMap paths26).Nodup := by decide

theorem pairwise26_disjoint : DisjointFamily separatedFiveRoutes paths26 :=
  disjoint_of_flatMap_nodup _ _ vertices26_disjoint

theorem walks26_verified : FamilyWalks 26 paths26 := by
  intro r hr
  obtain ⟨_, _, _, _, hh, hl, hb, he, _⟩ := paths26_verified r hr
  exact ⟨trace_of_checked_steps _ _ _ _ hh hl he, hb⟩

theorem paths26_shortest :
    ∀ r ∈ separatedFiveRoutes, (paths26 r).length-1 =
      distance (bits 10 (r.p*r.q)) (bits 10 (endpoint 26 r.p r.q)) := by decide

theorem statistics26 :
    separatedFiveRoutes.length = 55 ∧
    (separatedFiveRoutes.map (fun r => (paths26 r).length-1)).sum = 318 ∧
    separatedFiveRoutes.foldl (fun k r => max k ((paths26 r).length-1)) 0 = 9 ∧
    (separatedFiveRoutes.flatMap paths26).length = 373 := by decide

theorem router26_verified :
    ∀ r ∈ separatedFiveRoutes,
      iterate next26 ((paths26 r).length-1) (r.p*r.q) = endpoint 26 r.p r.q ∧
      next26 (endpoint 26 r.p r.q) = endpoint 26 r.p r.q := by decide

theorem router26_nine_steps :
    ∀ r ∈ separatedFiveRoutes,
      iterate next26 9 (r.p*r.q) = endpoint 26 r.p r.q := by decide

theorem next26_preserves_width : ∀ w : Fin 1024, next26 w.val < 1024 := by decide

theorem next26_step_sound :
    ∀ w : Fin 1024, next26 w.val = w.val ∨
      distance (bits 10 w.val) (bits 10 (next26 w.val)) = 1 := by decide

/-- All distinct ordered prime pairs are covered, via the already verified
complete list of pairs below 32. -/
theorem decoder26_correct_trial (p q : Fin 32)
    (hp : TrialPrime p.val) (hq : TrialPrime q.val) (hqp : q.val < p.val) :
    Converges next26 (p.val*q.val) (ReverseSentinel.packed 32 26 p.val q.val) := by
  obtain ⟨i, hip, hiq⟩ := separatedFive_domain_complete p q hp hq hqp
  have hi : separatedFiveRoutes[i] ∈ separatedFiveRoutes := List.getElem_mem _
  have hr := router26_verified _ hi
  rw [hip, hiq] at hr
  exact ⟨(paths26 separatedFiveRoutes[i]).length-1, hr⟩

theorem decoder26_correct (p q : Fin 32)
    (hp : BitRouteCore.IsPrime p.val) (hq : BitRouteCore.IsPrime q.val)
    (hqp : q.val < p.val) :
    Converges next26 (p.val*q.val) (ReverseSentinel.packed 32 26 p.val q.val) :=
  decoder26_correct_trial p q (ReverseSentinel.prime_to_trial _ hp)
    (ReverseSentinel.prime_to_trial _ hq) hqp

theorem decoder26_nine_steps (p q : Fin 32)
    (hp : BitRouteCore.IsPrime p.val) (hq : BitRouteCore.IsPrime q.val)
    (hqp : q.val < p.val) :
    iterate next26 9 (p.val*q.val) = ReverseSentinel.packed 32 26 p.val q.val := by
  obtain ⟨i, hip, hiq⟩ := separatedFive_domain_complete p q
    (ReverseSentinel.prime_to_trial _ hp) (ReverseSentinel.prime_to_trial _ hq) hqp
  have hi : separatedFiveRoutes[i] ∈ separatedFiveRoutes := List.getElem_mem _
  have hr := router26_nine_steps _ hi
  rw [hip, hiq] at hr
  exact hr

/-- Nine fixed applications suffice; terminals absorb any unused steps. -/
def recover26 (N : Nat) : Nat × Nat :=
  let z := iterate next26 9 N
  (z / 32, ReverseSentinel.decode 26 (z % 32))

/-- Actual recovery of both factors through the documented field decoder. -/
theorem recover26_both_factors (p q : Fin 32)
    (hp : BitRouteCore.IsPrime p.val) (hq : BitRouteCore.IsPrime q.val)
    (hqp : q.val < p.val) : recover26 (p.val*q.val) = (p.val,q.val) := by
  have hr := decoder26_nine_steps p q hp hq hqp
  have hu := ReverseSentinel.unpack 32 26 p.val q.val (by decide)
    ReverseSentinel.twenty_seven_not_prime q.isLt hq
  simp only [recover26, hr]
  exact Prod.ext hu.1 hu.2

theorem hamming_sum26 : hammingSum 26 = 318 := by decide

/-- Even intersecting competitors need 318 edges for the c=26 endpoints. -/
theorem aggregate26_optimal (paths : SmallRoute → List Nat)
    (hw : FamilyWalks 26 paths) :
    318 ≤ (separatedFiveRoutes.map (fun r => (paths r).length-1)).sum := by
  have h := aggregate_hamming_bound hw
  rw [hamming_sum26] at h
  exact h

/-- Attainment plus a universal lower bound over all six admissible codes. -/
theorem six_sentinel_exact_optimum :
    26 ∈ admissibleConstants ∧ FamilyWalks 26 paths26 ∧
    DisjointFamily separatedFiveRoutes paths26 ∧
    (separatedFiveRoutes.map (fun r => (paths26 r).length-1)).sum = 318 ∧
    ∀ c ∈ admissibleConstants, ∀ paths : SmallRoute → List Nat,
      FamilyWalks c paths → DisjointFamily separatedFiveRoutes paths →
      318 ≤ (separatedFiveRoutes.map (fun r => (paths r).length-1)).sum := by
  exact ⟨by decide, walks26_verified, pairwise26_disjoint, statistics26.2.1,
    six_sentinel_aggregate_lower_bound⟩

/-- The same lower bound stated with ordinary primality for every in-range
even sentinel whose code does not collide with an odd-prime code. -/
theorem all_admissible_sentinels_lower_bound (c : Fin 32)
    (hc : c.val % 2 = 0 ∧ ¬ BitRouteCore.IsPrime (c.val+1))
    (paths : SmallRoute → List Nat)
    (hw : FamilyWalks c.val paths) (hd : DisjointFamily separatedFiveRoutes paths) :
    318 ≤ (separatedFiveRoutes.map (fun r => (paths r).length-1)).sum :=
  six_sentinel_aggregate_lower_bound c.val ((admissible_prime_classification c).mp hc)
    paths hw hd

end ReverseRoutePacking.Sentinel
