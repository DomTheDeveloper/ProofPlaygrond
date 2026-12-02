import Reverse.PackingCore
/-!
# Complete four- and five-bit current-word decoders

Author: Dom the Developer

All finite certificates use ordinary `decide`, checked by the Lean kernel.
The solver only discovers the displayed witnesses; no solver assertion is
assumed by these proofs.  These are finite tables, not a uniform algorithm.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ReverseRoutePacking

open ReverseRoutes


def rawFourRoutes : List SmallRoute :=
  [⟨3, 2, [6,38,34,50]⟩,
   ⟨5, 2, [10,2,66,82]⟩,
   ⟨7, 2, [14,46,110,102,98,114]⟩,
   ⟨11, 2, [22,54,182,178]⟩,
   ⟨13, 2, [26,18,146,210]⟩,
   ⟨5, 3, [15,11,3,19,83]⟩,
   ⟨7, 3, [21,17,81,113,115]⟩,
   ⟨11, 3, [33,49,51,179]⟩,
   ⟨13, 3, [39,167,135,131,147,211]⟩,
   ⟨7, 5, [35,99,97,101,117]⟩,
   ⟨11, 5, [55,53,181]⟩,
   ⟨13, 5, [65,69,85,213]⟩,
   ⟨11, 7, [77,13,5,7,23,151,183]⟩,
   ⟨13, 7, [91,95,87,215]⟩,
   ⟨13, 11, [143,139,155,219]⟩]

/-- Current-word-only function. Every unlisted word, including each terminal,
is fixed. One application advances one edge on any listed route. -/
def rawFourNext : Nat → Nat
  | 6 => 38
  | 38 => 34
  | 34 => 50
  | 10 => 2
  | 2 => 66
  | 66 => 82
  | 14 => 46
  | 46 => 110
  | 110 => 102
  | 102 => 98
  | 98 => 114
  | 22 => 54
  | 54 => 182
  | 182 => 178
  | 26 => 18
  | 18 => 146
  | 146 => 210
  | 15 => 11
  | 11 => 3
  | 3 => 19
  | 19 => 83
  | 21 => 17
  | 17 => 81
  | 81 => 113
  | 113 => 115
  | 33 => 49
  | 49 => 51
  | 51 => 179
  | 39 => 167
  | 167 => 135
  | 135 => 131
  | 131 => 147
  | 147 => 211
  | 35 => 99
  | 99 => 97
  | 97 => 101
  | 101 => 117
  | 55 => 53
  | 53 => 181
  | 65 => 69
  | 69 => 85
  | 85 => 213
  | 77 => 13
  | 13 => 5
  | 5 => 7
  | 7 => 23
  | 23 => 151
  | 151 => 183
  | 91 => 95
  | 95 => 87
  | 87 => 215
  | 143 => 139
  | 139 => 155
  | 155 => 219
  | x => x


theorem rawFour_routes_verified :
    ∀ r ∈ rawFourRoutes, RouteValid 4 false rawFourNext r := by
  decide

theorem rawFour_vertices_disjoint :
    (rawFourRoutes.flatMap SmallRoute.words).Nodup := by
  decide

theorem rawFour_pairwise_disjoint :
    DisjointFamily rawFourRoutes SmallRoute.words :=
  disjoint_of_flatMap_nodup _ _ rawFour_vertices_disjoint

theorem rawFour_genuine_walks : FamilyWalks 4 false rawFourRoutes SmallRoute.words := by
  intro r hr
  have h := rawFour_routes_verified r hr
  exact ⟨valid_trace h, h.2.2.2.2.2.2.1⟩

/-- Completeness for every distinct ordered pair of primes below 16. -/
theorem rawFour_domain_complete :
    ∀ p q : Fin 16, TrialPrime p.val → TrialPrime q.val → q.val < p.val →
      ∃ i : Fin rawFourRoutes.length,
        (rawFourRoutes[i]).p = p.val ∧ (rawFourRoutes[i]).q = q.val := by
  decide

theorem rawFour_router_verified :
    ∀ r ∈ rawFourRoutes,
      iterate rawFourNext (r.words.length - 1) (r.p*r.q) = endpoint 4 false r.p r.q ∧
      rawFourNext (endpoint 4 false r.p r.q) = endpoint 4 false r.p r.q := by
  decide

theorem rawFour_next_preserves_width :
    ∀ w : Fin 256, rawFourNext w.val < 256 := by
  decide

/-- The transition table is a legal cube move or an absorbing self-step
on every word in the fixed-width state space. -/
theorem rawFour_next_step_sound :
    ∀ w : Fin 256, rawFourNext w.val = w.val ∨
      distance (bits 8 w.val) (bits 8 (rawFourNext w.val)) = 1 := by
  decide

theorem rawFour_decoder_correct (p q : Fin 16)
    (hp : TrialPrime p.val) (hq : TrialPrime q.val) (hqp : q.val < p.val) :
    Converges rawFourNext (p.val*q.val) (endpoint 4 false p.val q.val) := by
  obtain ⟨i, hip, hiq⟩ := rawFour_domain_complete p q hp hq hqp
  have hm : rawFourRoutes[i] ∈ rawFourRoutes := List.getElem_mem _
  have hr := rawFour_router_verified _ hm
  rw [hip, hiq] at hr
  exact ⟨(rawFourRoutes[i]).words.length - 1, hr⟩

theorem rawFour_statistics :
    rawFourRoutes.length = 15 ∧
    (rawFourRoutes.map (fun r => r.words.length - 1)).sum = 54 ∧
    rawFourRoutes.foldl (fun longest r => max longest (r.words.length - 1)) 0 = 6 ∧
    (rawFourRoutes.flatMap SmallRoute.words).length = 69 := by
  decide

theorem rawFour_hamming_sum :
    (rawFourRoutes.map (fun r => distance (bits 8 (r.p*r.q))
      (bits 8 (endpoint 4 false r.p r.q)))).sum = 54 := by
  decide


theorem rawFour_route_lengths :
    ∀ r ∈ rawFourRoutes, r.words.length - 1 =
      distance (bits 8 (r.p*r.q)) (bits 8 (endpoint 4 false r.p r.q)) := by
  decide


/-- Aggregate edge optimum, even among competing walks that may intersect. -/
theorem rawFour_aggregate_optimal (paths : SmallRoute → List Nat)
    (h : FamilyWalks 4 false rawFourRoutes paths) :
    54 ≤ (rawFourRoutes.map (fun r => (paths r).length - 1)).sum := by
  have hb := family_hamming_lower_bound h
  rw [rawFour_hamming_sum] at hb
  exact hb


def separatedFourRoutes : List SmallRoute :=
  [⟨3, 2, [6,2,0,16,48]⟩,
   ⟨5, 2, [10,74,72,88,80]⟩,
   ⟨7, 2, [14,12,8,40,56,120,112]⟩,
   ⟨11, 2, [22,20,148,144,176]⟩,
   ⟨13, 2, [26,24,152,216,208]⟩,
   ⟨5, 3, [15,79,71,67,66,82]⟩,
   ⟨7, 3, [21,17,81,113,115,114]⟩,
   ⟨11, 3, [33,49,51,50,178]⟩,
   ⟨13, 3, [39,7,3,19,18,146,210]⟩,
   ⟨7, 5, [35,34,32,96,100,116]⟩,
   ⟨11, 5, [55,53,52,180]⟩,
   ⟨13, 5, [65,64,68,84,212]⟩,
   ⟨11, 7, [77,13,5,4,36,38,54,182]⟩,
   ⟨13, 7, [91,83,87,86,214]⟩,
   ⟨13, 11, [143,139,138,154,218]⟩]

/-- Current-word-only function. Every unlisted word, including each terminal,
is fixed. One application advances one edge on any listed route. -/
def separatedFourNext : Nat → Nat
  | 6 => 2
  | 2 => 0
  | 0 => 16
  | 16 => 48
  | 10 => 74
  | 74 => 72
  | 72 => 88
  | 88 => 80
  | 14 => 12
  | 12 => 8
  | 8 => 40
  | 40 => 56
  | 56 => 120
  | 120 => 112
  | 22 => 20
  | 20 => 148
  | 148 => 144
  | 144 => 176
  | 26 => 24
  | 24 => 152
  | 152 => 216
  | 216 => 208
  | 15 => 79
  | 79 => 71
  | 71 => 67
  | 67 => 66
  | 66 => 82
  | 21 => 17
  | 17 => 81
  | 81 => 113
  | 113 => 115
  | 115 => 114
  | 33 => 49
  | 49 => 51
  | 51 => 50
  | 50 => 178
  | 39 => 7
  | 7 => 3
  | 3 => 19
  | 19 => 18
  | 18 => 146
  | 146 => 210
  | 35 => 34
  | 34 => 32
  | 32 => 96
  | 96 => 100
  | 100 => 116
  | 55 => 53
  | 53 => 52
  | 52 => 180
  | 65 => 64
  | 64 => 68
  | 68 => 84
  | 84 => 212
  | 77 => 13
  | 13 => 5
  | 5 => 4
  | 4 => 36
  | 36 => 38
  | 38 => 54
  | 54 => 182
  | 91 => 83
  | 83 => 87
  | 87 => 86
  | 86 => 214
  | 143 => 139
  | 139 => 138
  | 138 => 154
  | 154 => 218
  | x => x


theorem separatedFour_routes_verified :
    ∀ r ∈ separatedFourRoutes, RouteValid 4 true separatedFourNext r := by
  decide

theorem separatedFour_vertices_disjoint :
    (separatedFourRoutes.flatMap SmallRoute.words).Nodup := by
  decide

theorem separatedFour_pairwise_disjoint :
    DisjointFamily separatedFourRoutes SmallRoute.words :=
  disjoint_of_flatMap_nodup _ _ separatedFour_vertices_disjoint

theorem separatedFour_genuine_walks : FamilyWalks 4 true separatedFourRoutes SmallRoute.words := by
  intro r hr
  have h := separatedFour_routes_verified r hr
  exact ⟨valid_trace h, h.2.2.2.2.2.2.1⟩

/-- Completeness for every distinct ordered pair of primes below 16. -/
theorem separatedFour_domain_complete :
    ∀ p q : Fin 16, TrialPrime p.val → TrialPrime q.val → q.val < p.val →
      ∃ i : Fin separatedFourRoutes.length,
        (separatedFourRoutes[i]).p = p.val ∧ (separatedFourRoutes[i]).q = q.val := by
  decide

theorem separatedFour_router_verified :
    ∀ r ∈ separatedFourRoutes,
      iterate separatedFourNext (r.words.length - 1) (r.p*r.q) = endpoint 4 true r.p r.q ∧
      separatedFourNext (endpoint 4 true r.p r.q) = endpoint 4 true r.p r.q := by
  decide

theorem separatedFour_next_preserves_width :
    ∀ w : Fin 256, separatedFourNext w.val < 256 := by
  decide

/-- The transition table is a legal cube move or an absorbing self-step
on every word in the fixed-width state space. -/
theorem separatedFour_next_step_sound :
    ∀ w : Fin 256, separatedFourNext w.val = w.val ∨
      distance (bits 8 w.val) (bits 8 (separatedFourNext w.val)) = 1 := by
  decide

theorem separatedFour_decoder_correct (p q : Fin 16)
    (hp : TrialPrime p.val) (hq : TrialPrime q.val) (hqp : q.val < p.val) :
    Converges separatedFourNext (p.val*q.val) (endpoint 4 true p.val q.val) := by
  obtain ⟨i, hip, hiq⟩ := separatedFour_domain_complete p q hp hq hqp
  have hm : separatedFourRoutes[i] ∈ separatedFourRoutes := List.getElem_mem _
  have hr := separatedFour_router_verified _ hm
  rw [hip, hiq] at hr
  exact ⟨(separatedFourRoutes[i]).words.length - 1, hr⟩

theorem separatedFour_statistics :
    separatedFourRoutes.length = 15 ∧
    (separatedFourRoutes.map (fun r => r.words.length - 1)).sum = 69 ∧
    separatedFourRoutes.foldl (fun longest r => max longest (r.words.length - 1)) 0 = 7 ∧
    (separatedFourRoutes.flatMap SmallRoute.words).length = 84 := by
  decide

theorem separatedFour_hamming_sum :
    (separatedFourRoutes.map (fun r => distance (bits 8 (r.p*r.q))
      (bits 8 (endpoint 4 true r.p r.q)))).sum = 69 := by
  decide


theorem separatedFour_route_lengths :
    ∀ r ∈ separatedFourRoutes, r.words.length - 1 =
      distance (bits 8 (r.p*r.q)) (bits 8 (endpoint 4 true r.p r.q)) := by
  decide


/-- Aggregate edge optimum, even among competing walks that may intersect. -/
theorem separatedFour_aggregate_optimal (paths : SmallRoute → List Nat)
    (h : FamilyWalks 4 true separatedFourRoutes paths) :
    69 ≤ (separatedFourRoutes.map (fun r => (paths r).length - 1)).sum := by
  have hb := family_hamming_lower_bound h
  rw [separatedFour_hamming_sum] at hb
  exact hb


def separatedFiveRoutes : List SmallRoute :=
  [⟨3, 2, [6,4,36,100,96]⟩,
   ⟨5, 2, [10,8,136,168,160]⟩,
   ⟨7, 2, [14,78,76,204,200,192,224]⟩,
   ⟨11, 2, [22,20,84,340,336,368,352]⟩,
   ⟨13, 2, [26,24,280,272,304,288,416]⟩,
   ⟨17, 2, [34,32,544]⟩,
   ⟨19, 2, [38,294,806,870,868,864,608]⟩,
   ⟨23, 2, [46,174,172,684,680,744,736]⟩,
   ⟨29, 2, [58,186,698,696,688,672,928]⟩,
   ⟨31, 2, [62,60,56,120,104,360,488,480,992]⟩,
   ⟨5, 3, [15,7,3,2,130,162]⟩,
   ⟨7, 3, [21,17,19,83,211,243,227,226]⟩,
   ⟨11, 3, [33,289,353,355,354]⟩,
   ⟨13, 3, [39,295,291,290,418]⟩,
   ⟨17, 3, [51,563,547,546]⟩,
   ⟨19, 3, [57,121,105,97,99,98,610]⟩,
   ⟨23, 3, [69,197,709,711,707,739,738]⟩,
   ⟨29, 3, [87,23,279,263,259,258,770,802,930]⟩,
   ⟨31, 3, [93,349,477,461,453,455,454,450,482,994]⟩,
   ⟨7, 5, [35,163,167,166,164,228]⟩,
   ⟨11, 5, [55,53,37,293,357,356]⟩,
   ⟨13, 5, [65,1,0,256,260,292,420]⟩,
   ⟨17, 5, [85,597,533,517,516,548]⟩,
   ⟨19, 5, [95,79,71,583,582,580,612]⟩,
   ⟨23, 5, [115,113,117,116,244,756,740]⟩,
   ⟨29, 5, [145,657,641,640,644,676,932]⟩,
   ⟨31, 5, [155,219,475,459,451,449,448,452,484,996]⟩,
   ⟨11, 7, [77,333,332,324,326,358]⟩,
   ⟨13, 7, [91,27,11,267,395,427,419,423,422]⟩,
   ⟨17, 7, [119,118,54,566,550]⟩,
   ⟨19, 7, [133,132,196,68,70,102,614]⟩,
   ⟨23, 7, [161,165,229,741,743,742]⟩,
   ⟨29, 7, [203,202,206,142,134,390,902,934]⟩,
   ⟨31, 7, [217,201,193,195,194,198,230,486,998]⟩,
   ⟨13, 11, [143,139,138,394,426]⟩,
   ⟨17, 11, [187,171,170,42,554]⟩,
   ⟨19, 11, [209,81,89,73,72,74,106,618]⟩,
   ⟨23, 11, [253,237,233,232,234,746]⟩,
   ⟨29, 11, [319,303,302,298,810,938]⟩,
   ⟨31, 11, [341,325,321,320,322,330,362,490,1002]⟩,
   ⟨17, 13, [221,157,29,13,12,524,556]⟩,
   ⟨19, 13, [247,231,103,101,109,621,620]⟩,
   ⟨23, 13, [299,43,41,40,44,108,236,748]⟩,
   ⟨29, 13, [377,313,297,296,300,812,940]⟩,
   ⟨31, 13, [403,387,385,384,388,396,428,492,1004]⟩,
   ⟨19, 17, [323,67,66,64,80,112,624]⟩,
   ⟨23, 17, [391,135,131,129,128,144,208,240,752]⟩,
   ⟨29, 17, [493,429,421,417,433,432,944]⟩,
   ⟨31, 17, [527,519,515,513,512,528,560,816,880,1008]⟩,
   ⟨23, 19, [437,181,177,176,178,242,754]⟩,
   ⟨29, 19, [551,679,678,674,690,946]⟩,
   ⟨31, 19, [589,581,577,576,578,594,626,882,1010]⟩,
   ⟨29, 23, [667,659,658,662,694,950]⟩,
   ⟨31, 23, [713,705,704,706,710,726,758,1014]⟩,
   ⟨31, 29, [899,897,896,900,908,924,956,1020]⟩]

/-- Current-word-only function. Every unlisted word, including each terminal,
is fixed. One application advances one edge on any listed route. -/
def separatedFiveNext : Nat → Nat
  | 6 => 4
  | 4 => 36
  | 36 => 100
  | 100 => 96
  | 10 => 8
  | 8 => 136
  | 136 => 168
  | 168 => 160
  | 14 => 78
  | 78 => 76
  | 76 => 204
  | 204 => 200
  | 200 => 192
  | 192 => 224
  | 22 => 20
  | 20 => 84
  | 84 => 340
  | 340 => 336
  | 336 => 368
  | 368 => 352
  | 26 => 24
  | 24 => 280
  | 280 => 272
  | 272 => 304
  | 304 => 288
  | 288 => 416
  | 34 => 32
  | 32 => 544
  | 38 => 294
  | 294 => 806
  | 806 => 870
  | 870 => 868
  | 868 => 864
  | 864 => 608
  | 46 => 174
  | 174 => 172
  | 172 => 684
  | 684 => 680
  | 680 => 744
  | 744 => 736
  | 58 => 186
  | 186 => 698
  | 698 => 696
  | 696 => 688
  | 688 => 672
  | 672 => 928
  | 62 => 60
  | 60 => 56
  | 56 => 120
  | 120 => 104
  | 104 => 360
  | 360 => 488
  | 488 => 480
  | 480 => 992
  | 15 => 7
  | 7 => 3
  | 3 => 2
  | 2 => 130
  | 130 => 162
  | 21 => 17
  | 17 => 19
  | 19 => 83
  | 83 => 211
  | 211 => 243
  | 243 => 227
  | 227 => 226
  | 33 => 289
  | 289 => 353
  | 353 => 355
  | 355 => 354
  | 39 => 295
  | 295 => 291
  | 291 => 290
  | 290 => 418
  | 51 => 563
  | 563 => 547
  | 547 => 546
  | 57 => 121
  | 121 => 105
  | 105 => 97
  | 97 => 99
  | 99 => 98
  | 98 => 610
  | 69 => 197
  | 197 => 709
  | 709 => 711
  | 711 => 707
  | 707 => 739
  | 739 => 738
  | 87 => 23
  | 23 => 279
  | 279 => 263
  | 263 => 259
  | 259 => 258
  | 258 => 770
  | 770 => 802
  | 802 => 930
  | 93 => 349
  | 349 => 477
  | 477 => 461
  | 461 => 453
  | 453 => 455
  | 455 => 454
  | 454 => 450
  | 450 => 482
  | 482 => 994
  | 35 => 163
  | 163 => 167
  | 167 => 166
  | 166 => 164
  | 164 => 228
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
  | 115 => 113
  | 113 => 117
  | 117 => 116
  | 116 => 244
  | 244 => 756
  | 756 => 740
  | 145 => 657
  | 657 => 641
  | 641 => 640
  | 640 => 644
  | 644 => 676
  | 676 => 932
  | 155 => 219
  | 219 => 475
  | 475 => 459
  | 459 => 451
  | 451 => 449
  | 449 => 448
  | 448 => 452
  | 452 => 484
  | 484 => 996
  | 77 => 333
  | 333 => 332
  | 332 => 324
  | 324 => 326
  | 326 => 358
  | 91 => 27
  | 27 => 11
  | 11 => 267
  | 267 => 395
  | 395 => 427
  | 427 => 419
  | 419 => 423
  | 423 => 422
  | 119 => 118
  | 118 => 54
  | 54 => 566
  | 566 => 550
  | 133 => 132
  | 132 => 196
  | 196 => 68
  | 68 => 70
  | 70 => 102
  | 102 => 614
  | 161 => 165
  | 165 => 229
  | 229 => 741
  | 741 => 743
  | 743 => 742
  | 203 => 202
  | 202 => 206
  | 206 => 142
  | 142 => 134
  | 134 => 390
  | 390 => 902
  | 902 => 934
  | 217 => 201
  | 201 => 193
  | 193 => 195
  | 195 => 194
  | 194 => 198
  | 198 => 230
  | 230 => 486
  | 486 => 998
  | 143 => 139
  | 139 => 138
  | 138 => 394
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
  | 417 => 433
  | 433 => 432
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
  | 679 => 678
  | 678 => 674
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
  | x => x


theorem separatedFive_routes_verified :
    ∀ r ∈ separatedFiveRoutes, RouteValid 5 true separatedFiveNext r := by
  decide

theorem separatedFive_vertices_disjoint :
    (separatedFiveRoutes.flatMap SmallRoute.words).Nodup := by
  decide

theorem separatedFive_pairwise_disjoint :
    DisjointFamily separatedFiveRoutes SmallRoute.words :=
  disjoint_of_flatMap_nodup _ _ separatedFive_vertices_disjoint

theorem separatedFive_genuine_walks : FamilyWalks 5 true separatedFiveRoutes SmallRoute.words := by
  intro r hr
  have h := separatedFive_routes_verified r hr
  exact ⟨valid_trace h, h.2.2.2.2.2.2.1⟩

/-- Completeness for every distinct ordered pair of primes below 32. -/
theorem separatedFive_domain_complete :
    ∀ p q : Fin 32, TrialPrime p.val → TrialPrime q.val → q.val < p.val →
      ∃ i : Fin separatedFiveRoutes.length,
        (separatedFiveRoutes[i]).p = p.val ∧ (separatedFiveRoutes[i]).q = q.val := by
  decide

theorem separatedFive_router_verified :
    ∀ r ∈ separatedFiveRoutes,
      iterate separatedFiveNext (r.words.length - 1) (r.p*r.q) = endpoint 5 true r.p r.q ∧
      separatedFiveNext (endpoint 5 true r.p r.q) = endpoint 5 true r.p r.q := by
  decide

theorem separatedFive_next_preserves_width :
    ∀ w : Fin 1024, separatedFiveNext w.val < 1024 := by
  decide

/-- The transition table is a legal cube move or an absorbing self-step
on every word in the fixed-width state space. -/
theorem separatedFive_next_step_sound :
    ∀ w : Fin 1024, separatedFiveNext w.val = w.val ∨
      distance (bits 10 w.val) (bits 10 (separatedFiveNext w.val)) = 1 := by
  decide

theorem separatedFive_decoder_correct (p q : Fin 32)
    (hp : TrialPrime p.val) (hq : TrialPrime q.val) (hqp : q.val < p.val) :
    Converges separatedFiveNext (p.val*q.val) (endpoint 5 true p.val q.val) := by
  obtain ⟨i, hip, hiq⟩ := separatedFive_domain_complete p q hp hq hqp
  have hm : separatedFiveRoutes[i] ∈ separatedFiveRoutes := List.getElem_mem _
  have hr := separatedFive_router_verified _ hm
  rw [hip, hiq] at hr
  exact ⟨(separatedFiveRoutes[i]).words.length - 1, hr⟩

theorem separatedFive_statistics :
    separatedFiveRoutes.length = 55 ∧
    (separatedFiveRoutes.map (fun r => r.words.length - 1)).sum = 330 ∧
    separatedFiveRoutes.foldl (fun longest r => max longest (r.words.length - 1)) 0 = 9 ∧
    (separatedFiveRoutes.flatMap SmallRoute.words).length = 385 := by
  decide

theorem separatedFive_hamming_sum :
    (separatedFiveRoutes.map (fun r => distance (bits 10 (r.p*r.q))
      (bits 10 (endpoint 5 true r.p r.q)))).sum = 328 := by
  decide


theorem separatedFive_route_lengths :
    ∀ r ∈ separatedFiveRoutes, r.words.length - 1 =
      distance (bits 10 (r.p*r.q)) (bits 10 (endpoint 5 true r.p r.q)) + (if r.p = 19 ∧ r.q = 2 then 2 else 0) := by
  decide


end ReverseRoutePacking
