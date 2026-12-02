import Reverse.SentinelCertificates
import Reverse.SentinelEncoding
/-!
# The top sentinel and the exact five-bit optimum over all 32 constants

Author: Dom the Developer

The code b-2 is unused by any odd smaller factor in an ordered pair
2 <= q < p < b. This encoding is valid at every binary width n >= 2.
The explicit width-five table below is a finite construction; these results
do not establish efficient uniform all-width routing or synthesis.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ReverseRoutePacking.TopSentinel

open ReverseRoutes

/-- The top code b-2 cannot be an odd smaller-factor code q-1. -/
theorem top_code_decodes (b p q : Nat) (hb : 4 ≤ b) (hq : 2 ≤ q)
    (hqp : q < p) (hpb : p < b) :
    ReverseSentinel.decode (b-2) (ReverseSentinel.code (b-2) q) = q := by
  by_cases hq2 : q = 2
  · simp [ReverseSentinel.code, ReverseSentinel.decode, hq2]
  · have hne : q-1 ≠ b-2 := by omega
    simp only [ReverseSentinel.code, hq2, ite_false, ReverseSentinel.decode, hne]
    omega

/-- Both factors can be read from the same encoded word, without any
assumption about whether the largest representable odd number is prime. -/
theorem top_unpack (b p q : Nat) (hb : 4 ≤ b) (hq : 2 ≤ q)
    (hqp : q < p) (hpb : p < b) :
    ReverseSentinel.packed b (b-2) p q / b = p ∧
    ReverseSentinel.decode (b-2) (ReverseSentinel.packed b (b-2) p q % b) = q := by
  have hc : b-2 < b := by omega
  have hqb : q < b := by omega
  exact ⟨ReverseSentinel.packed_div b (b-2) p q hc hqb,
    by rw [ReverseSentinel.packed_mod b (b-2) p q hc hqb]
       exact top_code_decodes b p q hb hq hqp hpb⟩

theorem top_packed_injective (b p q r s : Nat) (hb : 4 ≤ b)
    (hq : 2 ≤ q) (hqp : q < p) (hpb : p < b)
    (hs : 2 ≤ s) (hsr : s < r) (hrb : r < b)
    (he : ReverseSentinel.packed b (b-2) p q = ReverseSentinel.packed b (b-2) r s) :
    p = r ∧ q = s := by
  have hleft := top_unpack b p q hb hq hqp hpb
  have hright := top_unpack b r s hb hs hsr hrb
  have hdiv := congrArg (fun x => x / b) he
  have hmod := congrArg (fun x => ReverseSentinel.decode (b-2) (x % b)) he
  exact ⟨by simpa only [hleft.1, hright.1] using hdiv,
    by simpa only [hleft.2, hright.2] using hmod⟩

theorem top_fits_every_width (n p q : Nat) (hn : 2 ≤ n)
    (hqp : q < p) (hp : p < 2^n) :
    ReverseSentinel.packed (2^n) (2^n-2) p q < 2^(2*n) := by
  have hb : 2^2 ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
  have hc : 2^n-2 < 2^n := by omega
  have hq : q < 2^n := by omega
  have h := ReverseSentinel.packed_lt_square (2^n) (2^n-2) p q hc hp hq
  simpa only [Nat.two_mul, Nat.pow_add] using h

theorem top_unpack_every_width (n p q : Nat) (hn : 2 ≤ n) (hq : 2 ≤ q)
    (hqp : q < p) (hp : p < 2^n) :
    ReverseSentinel.packed (2^n) (2^n-2) p q / 2^n = p ∧
    ReverseSentinel.decode (2^n-2)
      (ReverseSentinel.packed (2^n) (2^n-2) p q % 2^n) = q := by
  have hb : 2^2 ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
  exact top_unpack (2^n) p q (by omega) hq hqp hp

theorem power_base_even (n : Nat) (hn : 1 ≤ n) : (2^n) % 2 = 0 := by
  cases n with
  | zero => omega
  | succ k => simp [Nat.pow_succ]

/-- Top-sentinel prime terminals remain disjoint from every promised root. -/
theorem top_terminals_not_products (n p q r s : Nat) (hn : 2 ≤ n)
    (hq : BitRouteCore.IsPrime q) (hqp : q < p)
    (hr : BitRouteCore.IsPrime r) (hs : BitRouteCore.IsPrime s)
    (hsr : s < r) (hrb : r < 2^n) :
    ReverseSentinel.packed (2^n) (2^n-2) p q ≠ r*s := by
  have hb : 2^2 ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
  have he := power_base_even n (by omega)
  have hc : (2^n-2) % 2 = 0 := by omega
  exact ReverseSentinel.packed_not_product (2^n) (2^n-2) p q r s
    (by omega) he hc hq hqp hr hs hsr hrb

-- BEGIN GENERATED FIVE-BIT CERTIFICATE

def paths30 (r : SmallRoute) : List Nat :=
  match r.p, r.q with
  | 3, 2 => [6,70,78,110,126]
  | 5, 2 => [10,138,154,158,190]
  | 7, 2 => [14,30,94,222,254]
  | 11, 2 => [22,86,342,350,382]
  | 13, 2 => [26,282,286,414,446]
  | 17, 2 => [34,50,562,570,574]
  | 19, 2 => [38,54,118,630,638]
  | 23, 2 => [46,174,238,750,766]
  | 29, 2 => [58,186,698,702,958]
  | 31, 2 => [62,318,830,894,1022]
  | 5, 3 => [15,7,3,2,130,162]
  | 7, 3 => [21,17,16,18,82,114,98,226]
  | 11, 3 => [33,289,288,352,354]
  | 13, 3 => [39,167,423,419,418]
  | 17, 3 => [51,563,547,546]
  | 19, 3 => [57,49,48,32,544,608,610]
  | 23, 3 => [69,197,229,225,737,736,738]
  | 29, 3 => [87,23,279,263,295,291,290,802,930]
  | 31, 3 => [93,349,333,461,453,449,448,450,482,994]
  | 7, 5 => [35,99,97,96,224,228]
  | 11, 5 => [55,53,37,293,357,356]
  | 13, 5 => [65,1,0,256,260,292,420]
  | 17, 5 => [85,597,533,517,516,548]
  | 19, 5 => [95,79,71,583,582,580,612]
  | 23, 5 => [115,627,611,609,613,741,740]
  | 29, 5 => [145,149,148,180,164,676,932]
  | 31, 5 => [155,153,137,136,140,132,196,452,484,996]
  | 11, 7 => [77,76,68,324,326,358]
  | 13, 7 => [91,27,11,267,259,258,262,294,422]
  | 17, 7 => [119,631,567,566,550]
  | 19, 7 => [133,5,4,36,100,102,614]
  | 23, 7 => [161,163,227,739,743,742]
  | 29, 7 => [203,202,206,142,134,166,678,934]
  | 31, 7 => [217,201,193,192,194,198,230,486,998]
  | 13, 11 => [143,139,395,394,426]
  | 17, 11 => [187,171,170,42,554]
  | 19, 11 => [209,81,89,73,72,74,106,618]
  | 23, 11 => [253,237,233,232,234,746]
  | 29, 11 => [319,303,302,298,810,938]
  | 31, 11 => [341,325,321,320,322,330,362,490,1002]
  | 17, 13 => [221,157,29,13,12,524,556]
  | 19, 13 => [247,231,103,101,109,621,620]
  | 23, 13 => [299,43,41,40,44,108,236,748]
  | 29, 13 => [377,313,297,296,300,812,940]
  | 31, 13 => [403,387,385,384,388,396,428,492,1004]
  | 19, 17 => [323,67,66,64,80,112,624]
  | 23, 17 => [391,135,131,129,128,144,208,240,752]
  | 29, 17 => [493,429,421,417,416,432,944]
  | 31, 17 => [527,519,515,513,512,528,560,816,880,1008]
  | 23, 19 => [437,181,177,176,178,242,754]
  | 29, 19 => [551,679,675,674,690,946]
  | 31, 19 => [589,581,577,576,578,594,626,882,1010]
  | 29, 23 => [667,659,658,662,694,950]
  | 31, 23 => [713,705,704,706,710,726,758,1014]
  | 31, 29 => [899,897,896,900,908,924,956,1020]
  | _, _ => []

/-- One current-word transition; all unlisted words are fixed. -/
def next30 : Nat → Nat
  | 6 => 70
  | 70 => 78
  | 78 => 110
  | 110 => 126
  | 10 => 138
  | 138 => 154
  | 154 => 158
  | 158 => 190
  | 14 => 30
  | 30 => 94
  | 94 => 222
  | 222 => 254
  | 22 => 86
  | 86 => 342
  | 342 => 350
  | 350 => 382
  | 26 => 282
  | 282 => 286
  | 286 => 414
  | 414 => 446
  | 34 => 50
  | 50 => 562
  | 562 => 570
  | 570 => 574
  | 38 => 54
  | 54 => 118
  | 118 => 630
  | 630 => 638
  | 46 => 174
  | 174 => 238
  | 238 => 750
  | 750 => 766
  | 58 => 186
  | 186 => 698
  | 698 => 702
  | 702 => 958
  | 62 => 318
  | 318 => 830
  | 830 => 894
  | 894 => 1022
  | 15 => 7
  | 7 => 3
  | 3 => 2
  | 2 => 130
  | 130 => 162
  | 21 => 17
  | 17 => 16
  | 16 => 18
  | 18 => 82
  | 82 => 114
  | 114 => 98
  | 98 => 226
  | 33 => 289
  | 289 => 288
  | 288 => 352
  | 352 => 354
  | 39 => 167
  | 167 => 423
  | 423 => 419
  | 419 => 418
  | 51 => 563
  | 563 => 547
  | 547 => 546
  | 57 => 49
  | 49 => 48
  | 48 => 32
  | 32 => 544
  | 544 => 608
  | 608 => 610
  | 69 => 197
  | 197 => 229
  | 229 => 225
  | 225 => 737
  | 737 => 736
  | 736 => 738
  | 87 => 23
  | 23 => 279
  | 279 => 263
  | 263 => 295
  | 295 => 291
  | 291 => 290
  | 290 => 802
  | 802 => 930
  | 93 => 349
  | 349 => 333
  | 333 => 461
  | 461 => 453
  | 453 => 449
  | 449 => 448
  | 448 => 450
  | 450 => 482
  | 482 => 994
  | 35 => 99
  | 99 => 97
  | 97 => 96
  | 96 => 224
  | 224 => 228
  | 55 => 53
  | 53 => 37
  | 37 => 293
  | 293 => 357
  | 357 => 356
  | 65 => 1
  | 1 => 0
  | 0 => 256
  | 256 => 260
  | 260 => 292
  | 292 => 420
  | 85 => 597
  | 597 => 533
  | 533 => 517
  | 517 => 516
  | 516 => 548
  | 95 => 79
  | 79 => 71
  | 71 => 583
  | 583 => 582
  | 582 => 580
  | 580 => 612
  | 115 => 627
  | 627 => 611
  | 611 => 609
  | 609 => 613
  | 613 => 741
  | 741 => 740
  | 145 => 149
  | 149 => 148
  | 148 => 180
  | 180 => 164
  | 164 => 676
  | 676 => 932
  | 155 => 153
  | 153 => 137
  | 137 => 136
  | 136 => 140
  | 140 => 132
  | 132 => 196
  | 196 => 452
  | 452 => 484
  | 484 => 996
  | 77 => 76
  | 76 => 68
  | 68 => 324
  | 324 => 326
  | 326 => 358
  | 91 => 27
  | 27 => 11
  | 11 => 267
  | 267 => 259
  | 259 => 258
  | 258 => 262
  | 262 => 294
  | 294 => 422
  | 119 => 631
  | 631 => 567
  | 567 => 566
  | 566 => 550
  | 133 => 5
  | 5 => 4
  | 4 => 36
  | 36 => 100
  | 100 => 102
  | 102 => 614
  | 161 => 163
  | 163 => 227
  | 227 => 739
  | 739 => 743
  | 743 => 742
  | 203 => 202
  | 202 => 206
  | 206 => 142
  | 142 => 134
  | 134 => 166
  | 166 => 678
  | 678 => 934
  | 217 => 201
  | 201 => 193
  | 193 => 192
  | 192 => 194
  | 194 => 198
  | 198 => 230
  | 230 => 486
  | 486 => 998
  | 143 => 139
  | 139 => 395
  | 395 => 394
  | 394 => 426
  | 187 => 171
  | 171 => 170
  | 170 => 42
  | 42 => 554
  | 209 => 81
  | 81 => 89
  | 89 => 73
  | 73 => 72
  | 72 => 74
  | 74 => 106
  | 106 => 618
  | 253 => 237
  | 237 => 233
  | 233 => 232
  | 232 => 234
  | 234 => 746
  | 319 => 303
  | 303 => 302
  | 302 => 298
  | 298 => 810
  | 810 => 938
  | 341 => 325
  | 325 => 321
  | 321 => 320
  | 320 => 322
  | 322 => 330
  | 330 => 362
  | 362 => 490
  | 490 => 1002
  | 221 => 157
  | 157 => 29
  | 29 => 13
  | 13 => 12
  | 12 => 524
  | 524 => 556
  | 247 => 231
  | 231 => 103
  | 103 => 101
  | 101 => 109
  | 109 => 621
  | 621 => 620
  | 299 => 43
  | 43 => 41
  | 41 => 40
  | 40 => 44
  | 44 => 108
  | 108 => 236
  | 236 => 748
  | 377 => 313
  | 313 => 297
  | 297 => 296
  | 296 => 300
  | 300 => 812
  | 812 => 940
  | 403 => 387
  | 387 => 385
  | 385 => 384
  | 384 => 388
  | 388 => 396
  | 396 => 428
  | 428 => 492
  | 492 => 1004
  | 323 => 67
  | 67 => 66
  | 66 => 64
  | 64 => 80
  | 80 => 112
  | 112 => 624
  | 391 => 135
  | 135 => 131
  | 131 => 129
  | 129 => 128
  | 128 => 144
  | 144 => 208
  | 208 => 240
  | 240 => 752
  | 493 => 429
  | 429 => 421
  | 421 => 417
  | 417 => 416
  | 416 => 432
  | 432 => 944
  | 527 => 519
  | 519 => 515
  | 515 => 513
  | 513 => 512
  | 512 => 528
  | 528 => 560
  | 560 => 816
  | 816 => 880
  | 880 => 1008
  | 437 => 181
  | 181 => 177
  | 177 => 176
  | 176 => 178
  | 178 => 242
  | 242 => 754
  | 551 => 679
  | 679 => 675
  | 675 => 674
  | 674 => 690
  | 690 => 946
  | 589 => 581
  | 581 => 577
  | 577 => 576
  | 576 => 578
  | 578 => 594
  | 594 => 626
  | 626 => 882
  | 882 => 1010
  | 667 => 659
  | 659 => 658
  | 658 => 662
  | 662 => 694
  | 694 => 950
  | 713 => 705
  | 705 => 704
  | 704 => 706
  | 706 => 710
  | 710 => 726
  | 726 => 758
  | 758 => 1014
  | 899 => 897
  | 897 => 896
  | 896 => 900
  | 900 => 908
  | 908 => 924
  | 924 => 956
  | 956 => 1020
  | w => w

def Valid30 (r : SmallRoute) : Prop :=
  TrialPrime r.p ∧ TrialPrime r.q ∧ r.q < r.p ∧ r.p < 32 ∧
  (paths30 r).head? = some (r.p*r.q) ∧
  (paths30 r).getLast? = some (Sentinel.endpoint 30 r.p r.q) ∧
  (∀ w ∈ paths30 r, w < 1024) ∧
  ReverseRoutePacking.oneBitSteps 10 (paths30 r) = true ∧
  followsNext next30 (paths30 r) = true

instance (r : SmallRoute) : Decidable (Valid30 r) := by
  unfold Valid30
  infer_instance

theorem paths30_verified : ∀ r ∈ separatedFiveRoutes, Valid30 r := by decide

theorem vertices30_disjoint : (separatedFiveRoutes.flatMap paths30).Nodup := by decide

theorem pairwise30_disjoint : DisjointFamily separatedFiveRoutes paths30 :=
  disjoint_of_flatMap_nodup _ _ vertices30_disjoint

theorem walks30_verified : Sentinel.FamilyWalks 30 paths30 := by
  intro r hr
  obtain ⟨_, _, _, _, hh, hl, hb, he, _⟩ := paths30_verified r hr
  exact ⟨trace_of_checked_steps _ _ _ _ hh hl he, hb⟩

theorem paths30_shortest :
    ∀ r ∈ separatedFiveRoutes, (paths30 r).length-1 =
      distance (bits 10 (r.p*r.q)) (bits 10 (Sentinel.endpoint 30 r.p r.q)) := by decide

theorem statistics30 :
    separatedFiveRoutes.length = 55 ∧
    (separatedFiveRoutes.map (fun r => (paths30 r).length-1)).sum = 316 ∧
    separatedFiveRoutes.foldl (fun k r => max k ((paths30 r).length-1)) 0 = 9 ∧
    (separatedFiveRoutes.flatMap paths30).length = 371 := by decide

theorem router30_verified :
    ∀ r ∈ separatedFiveRoutes,
      iterate next30 ((paths30 r).length-1) (r.p*r.q) = Sentinel.endpoint 30 r.p r.q ∧
      next30 (Sentinel.endpoint 30 r.p r.q) = Sentinel.endpoint 30 r.p r.q := by decide

theorem router30_nine_steps :
    ∀ r ∈ separatedFiveRoutes,
      iterate next30 9 (r.p*r.q) = Sentinel.endpoint 30 r.p r.q := by decide

theorem next30_preserves_width : ∀ w : Fin 1024, next30 w.val < 1024 := by decide

theorem next30_step_sound :
    ∀ w : Fin 1024, next30 w.val = w.val ∨
      distance (bits 10 w.val) (bits 10 (next30 w.val)) = 1 := by decide

/-- Completeness uses the verified complete list of ordered pairs below 32. -/
theorem decoder30_correct_trial (p q : Fin 32)
    (hp : TrialPrime p.val) (hq : TrialPrime q.val) (hqp : q.val < p.val) :
    Converges next30 (p.val*q.val) (ReverseSentinel.packed 32 30 p.val q.val) := by
  obtain ⟨i, hip, hiq⟩ := separatedFive_domain_complete p q hp hq hqp
  have hi : separatedFiveRoutes[i] ∈ separatedFiveRoutes := List.getElem_mem _
  have hr := router30_verified _ hi
  rw [hip, hiq] at hr
  exact ⟨(paths30 separatedFiveRoutes[i]).length-1, hr⟩

theorem decoder30_correct (p q : Fin 32)
    (hp : BitRouteCore.IsPrime p.val) (hq : BitRouteCore.IsPrime q.val)
    (hqp : q.val < p.val) :
    Converges next30 (p.val*q.val) (ReverseSentinel.packed 32 30 p.val q.val) :=
  decoder30_correct_trial p q (ReverseSentinel.prime_to_trial _ hp)
    (ReverseSentinel.prime_to_trial _ hq) hqp

theorem decoder30_nine_steps (p q : Fin 32)
    (hp : BitRouteCore.IsPrime p.val) (hq : BitRouteCore.IsPrime q.val)
    (hqp : q.val < p.val) :
    iterate next30 9 (p.val*q.val) = ReverseSentinel.packed 32 30 p.val q.val := by
  obtain ⟨i, hip, hiq⟩ := separatedFive_domain_complete p q
    (ReverseSentinel.prime_to_trial _ hp) (ReverseSentinel.prime_to_trial _ hq) hqp
  have hi : separatedFiveRoutes[i] ∈ separatedFiveRoutes := List.getElem_mem _
  have hr := router30_nine_steps _ hi
  rw [hip, hiq] at hr
  exact hr

/-- Nine fixed applications suffice because reached terminals are absorbing. -/
def recover30 (N : Nat) : Nat × Nat :=
  let z := iterate next30 9 N
  (z / 32, ReverseSentinel.decode 30 (z % 32))

theorem recover30_both_factors (p q : Fin 32)
    (hp : BitRouteCore.IsPrime p.val) (hq : BitRouteCore.IsPrime q.val)
    (hqp : q.val < p.val) : recover30 (p.val*q.val) = (p.val,q.val) := by
  have hr := decoder30_nine_steps p q hp hq hqp
  have hu := top_unpack 32 p.val q.val (by decide) (by have := hq.1; omega) hqp p.isLt
  simp only [recover30, hr]
  exact Prod.ext hu.1 hu.2

theorem hamming_sum30 : Sentinel.hammingSum 30 = 316 := by decide

theorem aggregate30_optimal (paths : SmallRoute → List Nat)
    (hw : Sentinel.FamilyWalks 30 paths) :
    316 ≤ (separatedFiveRoutes.map (fun r => (paths r).length-1)).sum := by
  have h := Sentinel.aggregate_hamming_bound hw
  rw [hamming_sum30] at h
  exact h

/-- This finite bound includes every constant, even codes that cannot
support a valid disjoint decoder. The only exception is c=14. -/
theorem all_constants_hamming_except14 :
    ∀ c : Fin 32, c.val ≠ 14 → 316 ≤ Sentinel.hammingSum c.val := by decide

/-- Lower bound over every possible five-bit constant for the smaller
factor two, with the odd-prime code fixed at q-1. -/
theorem all_constants_aggregate_lower_bound (c : Fin 32)
    (paths : SmallRoute → List Nat)
    (hw : Sentinel.FamilyWalks c.val paths)
    (hd : DisjointFamily separatedFiveRoutes paths) :
    316 ≤ (separatedFiveRoutes.map (fun r => (paths r).length-1)).sum := by
  by_cases hc : c.val = 14
  · have hw14 : Sentinel.FamilyWalks 14 paths := by simpa [hc] using hw
    have h := Sentinel.fourteen_aggregate_lower_bound paths hw14 hd
    omega
  · exact Nat.le_trans (all_constants_hamming_except14 c hc)
      (Sentinel.aggregate_hamming_bound hw)

/-- The c=30 family attains the exact optimum over all 32 constants.
This theorem does not vary the odd-prime code or the cube edge relation. -/
theorem all_constants_exact_optimum :
    Sentinel.FamilyWalks 30 paths30 ∧
    DisjointFamily separatedFiveRoutes paths30 ∧
    (separatedFiveRoutes.map (fun r => (paths30 r).length-1)).sum = 316 ∧
    ∀ c : Fin 32, ∀ paths : SmallRoute → List Nat,
      Sentinel.FamilyWalks c.val paths → DisjointFamily separatedFiveRoutes paths →
      316 ≤ (separatedFiveRoutes.map (fun r => (paths r).length-1)).sum := by
  exact ⟨walks30_verified, pairwise30_disjoint, statistics30.2.1,
    all_constants_aggregate_lower_bound⟩

end ReverseRoutePacking.TopSentinel
