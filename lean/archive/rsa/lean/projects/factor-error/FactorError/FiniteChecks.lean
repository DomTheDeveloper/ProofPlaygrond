import FactorError.Cases

namespace FactorError.FiniteChecks
open Cases
set_option maxRecDepth 24000
set_option maxHeartbeats 0

/-- Balanced traversal with logarithmic recursion depth. -/
def block (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => test a
  | k+1, a => block test k a && block test k (a+2^k)

theorem block_sound (f : ℕ→Bool) (k a : ℕ) (h : block f k a=true) {i : ℕ}
    (lo : a ≤ i) (hi : i < a+2^k) : f i=true := by
  induction k generalizing a with
  | zero =>
    simp at hi
    have e : i = a := by omega
    simpa [e,block] using h
  | succ k ih =>
    simp only [block,Bool.and_eq_true] at h
    rw [pow_succ] at hi
    rcases lt_or_ge i (a+2^k) with l|r
    · exact ih _ h.1 lo l
    · exact ih _ h.2 r (by omega)

def trialTest (d : ℕ) := decide (2000000<d ∨ n21%d≠0)

private theorem join_blocks {f : ℕ → Bool} {k a : ℕ}
    (left : block f k a=true) (right : block f k (a+2^k)=true) :
    block f (k+1) a=true := by simp only [block,left,right,Bool.true_and]

-- Separate opaque proof constants bound the memory used by kernel reduction.
private theorem tile0 : block trialTest 14 2=true := by decide +kernel
private theorem tile1 : block trialTest 14 16386=true := by decide +kernel
private theorem tile2 : block trialTest 14 32770=true := by decide +kernel
private theorem tile3 : block trialTest 14 49154=true := by decide +kernel
private theorem tile4 : block trialTest 14 65538=true := by decide +kernel
private theorem tile5 : block trialTest 14 81922=true := by decide +kernel
private theorem tile6 : block trialTest 14 98306=true := by decide +kernel
private theorem tile7 : block trialTest 14 114690=true := by decide +kernel
private theorem tile8 : block trialTest 14 131074=true := by decide +kernel
private theorem tile9 : block trialTest 14 147458=true := by decide +kernel
private theorem tile10 : block trialTest 14 163842=true := by decide +kernel
private theorem tile11 : block trialTest 14 180226=true := by decide +kernel
private theorem tile12 : block trialTest 14 196610=true := by decide +kernel
private theorem tile13 : block trialTest 14 212994=true := by decide +kernel
private theorem tile14 : block trialTest 14 229378=true := by decide +kernel
private theorem tile15 : block trialTest 14 245762=true := by decide +kernel
private theorem tile16 : block trialTest 14 262146=true := by decide +kernel
private theorem tile17 : block trialTest 14 278530=true := by decide +kernel
private theorem tile18 : block trialTest 14 294914=true := by decide +kernel
private theorem tile19 : block trialTest 14 311298=true := by decide +kernel
private theorem tile20 : block trialTest 14 327682=true := by decide +kernel
private theorem tile21 : block trialTest 14 344066=true := by decide +kernel
private theorem tile22 : block trialTest 14 360450=true := by decide +kernel
private theorem tile23 : block trialTest 14 376834=true := by decide +kernel
private theorem tile24 : block trialTest 14 393218=true := by decide +kernel
private theorem tile25 : block trialTest 14 409602=true := by decide +kernel
private theorem tile26 : block trialTest 14 425986=true := by decide +kernel
private theorem tile27 : block trialTest 14 442370=true := by decide +kernel
private theorem tile28 : block trialTest 14 458754=true := by decide +kernel
private theorem tile29 : block trialTest 14 475138=true := by decide +kernel
private theorem tile30 : block trialTest 14 491522=true := by decide +kernel
private theorem tile31 : block trialTest 14 507906=true := by decide +kernel
private theorem tile32 : block trialTest 14 524290=true := by decide +kernel
private theorem tile33 : block trialTest 14 540674=true := by decide +kernel
private theorem tile34 : block trialTest 14 557058=true := by decide +kernel
private theorem tile35 : block trialTest 14 573442=true := by decide +kernel
private theorem tile36 : block trialTest 14 589826=true := by decide +kernel
private theorem tile37 : block trialTest 14 606210=true := by decide +kernel
private theorem tile38 : block trialTest 14 622594=true := by decide +kernel
private theorem tile39 : block trialTest 14 638978=true := by decide +kernel
private theorem tile40 : block trialTest 14 655362=true := by decide +kernel
private theorem tile41 : block trialTest 14 671746=true := by decide +kernel
private theorem tile42 : block trialTest 14 688130=true := by decide +kernel
private theorem tile43 : block trialTest 14 704514=true := by decide +kernel
private theorem tile44 : block trialTest 14 720898=true := by decide +kernel
private theorem tile45 : block trialTest 14 737282=true := by decide +kernel
private theorem tile46 : block trialTest 14 753666=true := by decide +kernel
private theorem tile47 : block trialTest 14 770050=true := by decide +kernel
private theorem tile48 : block trialTest 14 786434=true := by decide +kernel
private theorem tile49 : block trialTest 14 802818=true := by decide +kernel
private theorem tile50 : block trialTest 14 819202=true := by decide +kernel
private theorem tile51 : block trialTest 14 835586=true := by decide +kernel
private theorem tile52 : block trialTest 14 851970=true := by decide +kernel
private theorem tile53 : block trialTest 14 868354=true := by decide +kernel
private theorem tile54 : block trialTest 14 884738=true := by decide +kernel
private theorem tile55 : block trialTest 14 901122=true := by decide +kernel
private theorem tile56 : block trialTest 14 917506=true := by decide +kernel
private theorem tile57 : block trialTest 14 933890=true := by decide +kernel
private theorem tile58 : block trialTest 14 950274=true := by decide +kernel
private theorem tile59 : block trialTest 14 966658=true := by decide +kernel
private theorem tile60 : block trialTest 14 983042=true := by decide +kernel
private theorem tile61 : block trialTest 14 999426=true := by decide +kernel
private theorem tile62 : block trialTest 14 1015810=true := by decide +kernel
private theorem tile63 : block trialTest 14 1032194=true := by decide +kernel
private theorem tile64 : block trialTest 14 1048578=true := by decide +kernel
private theorem tile65 : block trialTest 14 1064962=true := by decide +kernel
private theorem tile66 : block trialTest 14 1081346=true := by decide +kernel
private theorem tile67 : block trialTest 14 1097730=true := by decide +kernel
private theorem tile68 : block trialTest 14 1114114=true := by decide +kernel
private theorem tile69 : block trialTest 14 1130498=true := by decide +kernel
private theorem tile70 : block trialTest 14 1146882=true := by decide +kernel
private theorem tile71 : block trialTest 14 1163266=true := by decide +kernel
private theorem tile72 : block trialTest 14 1179650=true := by decide +kernel
private theorem tile73 : block trialTest 14 1196034=true := by decide +kernel
private theorem tile74 : block trialTest 14 1212418=true := by decide +kernel
private theorem tile75 : block trialTest 14 1228802=true := by decide +kernel
private theorem tile76 : block trialTest 14 1245186=true := by decide +kernel
private theorem tile77 : block trialTest 14 1261570=true := by decide +kernel
private theorem tile78 : block trialTest 14 1277954=true := by decide +kernel
private theorem tile79 : block trialTest 14 1294338=true := by decide +kernel
private theorem tile80 : block trialTest 14 1310722=true := by decide +kernel
private theorem tile81 : block trialTest 14 1327106=true := by decide +kernel
private theorem tile82 : block trialTest 14 1343490=true := by decide +kernel
private theorem tile83 : block trialTest 14 1359874=true := by decide +kernel
private theorem tile84 : block trialTest 14 1376258=true := by decide +kernel
private theorem tile85 : block trialTest 14 1392642=true := by decide +kernel
private theorem tile86 : block trialTest 14 1409026=true := by decide +kernel
private theorem tile87 : block trialTest 14 1425410=true := by decide +kernel
private theorem tile88 : block trialTest 14 1441794=true := by decide +kernel
private theorem tile89 : block trialTest 14 1458178=true := by decide +kernel
private theorem tile90 : block trialTest 14 1474562=true := by decide +kernel
private theorem tile91 : block trialTest 14 1490946=true := by decide +kernel
private theorem tile92 : block trialTest 14 1507330=true := by decide +kernel
private theorem tile93 : block trialTest 14 1523714=true := by decide +kernel
private theorem tile94 : block trialTest 14 1540098=true := by decide +kernel
private theorem tile95 : block trialTest 14 1556482=true := by decide +kernel
private theorem tile96 : block trialTest 14 1572866=true := by decide +kernel
private theorem tile97 : block trialTest 14 1589250=true := by decide +kernel
private theorem tile98 : block trialTest 14 1605634=true := by decide +kernel
private theorem tile99 : block trialTest 14 1622018=true := by decide +kernel
private theorem tile100 : block trialTest 14 1638402=true := by decide +kernel
private theorem tile101 : block trialTest 14 1654786=true := by decide +kernel
private theorem tile102 : block trialTest 14 1671170=true := by decide +kernel
private theorem tile103 : block trialTest 14 1687554=true := by decide +kernel
private theorem tile104 : block trialTest 14 1703938=true := by decide +kernel
private theorem tile105 : block trialTest 14 1720322=true := by decide +kernel
private theorem tile106 : block trialTest 14 1736706=true := by decide +kernel
private theorem tile107 : block trialTest 14 1753090=true := by decide +kernel
private theorem tile108 : block trialTest 14 1769474=true := by decide +kernel
private theorem tile109 : block trialTest 14 1785858=true := by decide +kernel
private theorem tile110 : block trialTest 14 1802242=true := by decide +kernel
private theorem tile111 : block trialTest 14 1818626=true := by decide +kernel
private theorem tile112 : block trialTest 14 1835010=true := by decide +kernel
private theorem tile113 : block trialTest 14 1851394=true := by decide +kernel
private theorem tile114 : block trialTest 14 1867778=true := by decide +kernel
private theorem tile115 : block trialTest 14 1884162=true := by decide +kernel
private theorem tile116 : block trialTest 14 1900546=true := by decide +kernel
private theorem tile117 : block trialTest 14 1916930=true := by decide +kernel
private theorem tile118 : block trialTest 14 1933314=true := by decide +kernel
private theorem tile119 : block trialTest 14 1949698=true := by decide +kernel
private theorem tile120 : block trialTest 14 1966082=true := by decide +kernel
private theorem tile121 : block trialTest 14 1982466=true := by decide +kernel
private theorem tile122 : block trialTest 14 1998850=true := by decide +kernel
private theorem tail_block {k a : ℕ} (h : 2000000<a) : block trialTest k a=true := by
  induction k generalizing a with
  | zero => simp [block,trialTest,h]
  | succ k ih => exact join_blocks (ih h) (ih (h.trans_le (Nat.le_add_right _ _)))

private theorem trial_block : block trialTest 21 2=true :=
  (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks tile0 tile1) (join_blocks tile2 tile3)) (join_blocks (join_blocks tile4 tile5) (join_blocks tile6 tile7))) (join_blocks (join_blocks (join_blocks tile8 tile9) (join_blocks tile10 tile11)) (join_blocks (join_blocks tile12 tile13) (join_blocks tile14 tile15)))) (join_blocks (join_blocks (join_blocks (join_blocks tile16 tile17) (join_blocks tile18 tile19)) (join_blocks (join_blocks tile20 tile21) (join_blocks tile22 tile23))) (join_blocks (join_blocks (join_blocks tile24 tile25) (join_blocks tile26 tile27)) (join_blocks (join_blocks tile28 tile29) (join_blocks tile30 tile31))))) (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks tile32 tile33) (join_blocks tile34 tile35)) (join_blocks (join_blocks tile36 tile37) (join_blocks tile38 tile39))) (join_blocks (join_blocks (join_blocks tile40 tile41) (join_blocks tile42 tile43)) (join_blocks (join_blocks tile44 tile45) (join_blocks tile46 tile47)))) (join_blocks (join_blocks (join_blocks (join_blocks tile48 tile49) (join_blocks tile50 tile51)) (join_blocks (join_blocks tile52 tile53) (join_blocks tile54 tile55))) (join_blocks (join_blocks (join_blocks tile56 tile57) (join_blocks tile58 tile59)) (join_blocks (join_blocks tile60 tile61) (join_blocks tile62 tile63)))))) (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks tile64 tile65) (join_blocks tile66 tile67)) (join_blocks (join_blocks tile68 tile69) (join_blocks tile70 tile71))) (join_blocks (join_blocks (join_blocks tile72 tile73) (join_blocks tile74 tile75)) (join_blocks (join_blocks tile76 tile77) (join_blocks tile78 tile79)))) (join_blocks (join_blocks (join_blocks (join_blocks tile80 tile81) (join_blocks tile82 tile83)) (join_blocks (join_blocks tile84 tile85) (join_blocks tile86 tile87))) (join_blocks (join_blocks (join_blocks tile88 tile89) (join_blocks tile90 tile91)) (join_blocks (join_blocks tile92 tile93) (join_blocks tile94 tile95))))) (join_blocks (join_blocks (join_blocks (join_blocks (join_blocks tile96 tile97) (join_blocks tile98 tile99)) (join_blocks (join_blocks tile100 tile101) (join_blocks tile102 tile103))) (join_blocks (join_blocks (join_blocks tile104 tile105) (join_blocks tile106 tile107)) (join_blocks (join_blocks tile108 tile109) (join_blocks tile110 tile111)))) (join_blocks (join_blocks (join_blocks (join_blocks tile112 tile113) (join_blocks tile114 tile115)) (join_blocks (join_blocks tile116 tile117) (join_blocks tile118 tile119))) (join_blocks (join_blocks (join_blocks tile120 tile121) (join_blocks tile122 (tail_block (by decide)))) (tail_block (by decide)))))))

theorem no_small_divisor {d : ℕ} (lo : 2 ≤ d) (hi : d ≤ 2000000) : ¬d∣n21 := by
  have h := block_sound trialTest 21 2 trial_block lo (show d<2+2^21 by omega)
  simp only [trialTest,decide_eq_true_eq] at h
  intro e
  exact (h.resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd e)

end FactorError.FiniteChecks
