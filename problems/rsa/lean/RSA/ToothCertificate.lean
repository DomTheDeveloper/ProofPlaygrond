import RSA.ToothMidpoint

/-! Finite data for the published 617-digit modulus. The certificate contains
one nonzero square root and the inverse of twice that root for each odd base.
The lifting theorem ranges over every exponent, including exponents above
the size at which the finite table was computed. -/
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000

namespace RSA.ToothCertificate
open RSA.ToothMidpoint

def N : Nat := 25195908475657893494027183240048398571429282126204032027777137836043662020707595556264018525880784406918290641249515082189298559149176184502808489120072844992687392807287776735971418347270261896375014971824691165077613379859095700097330459748808428401797429100642458691817195118746121515172654632282216869987549182422433637259085141865462043576798423387184774447920739934236584823824281198163815010674810451660377306056201619676256133844143603833904414952634432190114657544454178424020924616515723350778707749817125772467962926386356373289912154831438167899885040445364023527381951378636564391212010397122822120720357
def rootFloor : Nat := 158732191050391204174482508661063007579358463444809715795726627753579970080749948404278643259568101132671402056190021464753419480472816840646168575222628934671405739213477439533870489791038973166834068736234020361664820266987726919453356824138007381985796493621233035112849373047484148339095287142097834807844
def lower : Nat := rootFloor+1
def cap : Nat := 2^1024-1
def upper : Nat := (cap*cap+N)/(2*cap)
def cut : Nat := (lower+upper)/2
def period : Nat := 155742184560923018745772076796991401891678010225443327086697660278054843243225026233253647747693668625349106616256276341478919361086551896358481130488069247184121657766180121696750805804328025704436481484829564685282122273227373478370057961146899984102081716316046961578118869088981963882987440
def residue : Nat := 42107901163036805150149695070127287181216161539877726046453496000659018427145959198373219464214941370295013620880460760090242629948292922966913185964300242786365999302946319918112923668372135549719717722954250189233308268510391261389810977405198630524352420980249125817817153864542938832757251
def left : Nat := 159347647203332448616716426854890111593166033632002498938156218220487143833838538054597149573165713967910028462848211582111678705586414106852057993786421103914920177851642730777023852487162271487812968051986744089650037855290171168176220268287798771282626456988418162927628804314235517242463437340958443580531
def right : Nat := left+period

/-- (odd prime base, a square root, inverse of twice the root). -/
def entries : List (Nat × Nat × Nat) := [
  (3, 1, 2),
  (5, 2, 4),
  (7, 1, 4),
  (11, 2, 3),
  (13, 3, 11),
  (17, 8, 16),
  (19, 8, 6),
  (23, 9, 9),
  (29, 8, 20),
  (31, 5, 28),
  (37, 3, 31),
  (41, 11, 28),
  (43, 7, 40),
  (47, 10, 40),
  (53, 20, 4),
  (59, 13, 25),
  (61, 30, 60),
  (67, 26, 58),
  (71, 14, 33),
  (73, 31, 53),
  (79, 12, 56),
  (83, 34, 11),
  (89, 14, 35),
  (97, 39, 51),
  (101, 49, 67),
  (103, 25, 68),
  (107, 3, 18),
  (109, 39, 7),
  (113, 24, 73),
  (127, 31, 84),
  (131, 26, 63),
  (137, 49, 7),
  (139, 23, 136),
  (149, 53, 97),
  (151, 25, 148),
  (157, 45, 82),
  (163, 14, 99),
  (167, 24, 87),
  (173, 25, 45),
  (179, 80, 113),
  (181, 2, 136),
  (191, 37, 111),
  (193, 62, 179),
  (197, 15, 46),
  (199, 5, 20),
  (211, 37, 77),
  (223, 10, 145),
  (227, 51, 69),
  (229, 15, 84),
  (233, 77, 174),
  (239, 32, 183),
  (241, 1, 121),
  (251, 60, 228),
  (257, 48, 83),
  (263, 111, 186),
  (269, 80, 153),
  (271, 53, 248),
  (277, 76, 195),
  (281, 51, 135),
  (283, 8, 230),
  (293, 84, 75),
  (307, 56, 233),
  (311, 49, 73),
  (313, 16, 225),
  (317, 63, 78),
  (331, 162, 189),
  (337, 19, 204),
  (347, 28, 31),
  (349, 145, 278),
  (353, 113, 189),
  (359, 163, 87),
  (367, 46, 4),
  (373, 67, 103),
  (379, 184, 310),
  (383, 144, 129),
  (389, 4, 146),
  (397, 84, 26),
  (401, 189, 122),
  (409, 176, 287),
  (419, 131, 8),
  (421, 174, 173),
  (431, 35, 117),
  (433, 117, 198),
  (439, 162, 397),
  (443, 161, 216),
  (449, 181, 289),
  (457, 132, 206),
  (461, 57, 368),
  (463, 69, 359),
  (467, 37, 284),
  (479, 63, 460),
  (487, 8, 274),
  (491, 200, 232),
  (499, 111, 254),
  (503, 25, 332),
  (509, 214, 465),
  (521, 58, 265),
  (523, 161, 268),
  (541, 262, 350),
  (547, 130, 162),
  (557, 121, 412),
  (563, 6, 47),
  (569, 257, 300),
  (571, 149, 297),
  (577, 217, 347),
  (587, 210, 471),
  (593, 122, 192),
  (599, 74, 85),
  (601, 288, 24),
  (607, 97, 97),
  (613, 180, 550),
  (617, 182, 378),
  (619, 170, 548),
  (631, 35, 622),
  (641, 168, 517),
  (643, 316, 526),
  (647, 202, 213),
  (653, 21, 482),
  (659, 305, 390),
  (661, 304, 212),
  (673, 142, 282),
  (677, 71, 472),
  (683, 18, 19),
  (691, 117, 440),
  (701, 243, 313)
]

def trialPrime (p : Nat) := 2 ≤ p &&
  (List.range (p-2)).all (fun j => p % (j+2) != 0)

theorem all_bases : entries.map Prod.fst =
    ((List.range 702).filter (fun p => p%2 == 1 && trialPrime p)) := by
  set_option maxRecDepth 8000 in decide +kernel

theorem square_root_interval : rootFloor^2 < N ∧ N < (rootFloor+1)^2 := by decide
theorem period_budget : period * 2^42 ≤ upper-lower+1 ∧
    upper-lower+1 < period * 2^43 := by decide
theorem witness_positions : lower ≤ left ∧ left ≤ cut ∧ cut < right ∧ right ≤ upper ∧
    left%period = residue ∧ right%period = residue := by decide

def regular (e : Nat × Nat × Nat) : Prop :=
  let r : Int := e.1
  let y : Int := e.2.1
  let s : Int := e.2.2
  r ∣ y*y - ((residue : Int)^2 - N) ∧ r ∣ 2*y*s-1 ∧ r ∣ (period : Int)

instance (e : Nat × Nat × Nat) : Decidable (regular e) := by
  unfold regular
  infer_instance

theorem regular_table : entries.all (fun e => decide (regular e)) = true := by
  set_option maxRecDepth 8000 in decide +kernel

/-- All integer translates in the certificate class pass every odd base
and all its powers. The prime table supplies the divisibility witnesses. -/
theorem regular_translates (z : Int) (e : Nat × Nat × Nat) (he : e ∈ entries) :
    squareAtAllPowers (((residue : Int)+period*z)^2-N) (e.1 : Int) := by
  have h := (List.all_eq_true.mp regular_table) e he
  have hr : regular e := of_decide_eq_true h
  obtain ⟨⟨a,ha⟩, inv, ⟨b,hb⟩⟩ := hr
  apply unit_certificate (y := (e.2.1 : Int)) (s := (e.2.2 : Int)) _ inv
  refine ⟨a-b*z*(2*(residue : Int)+(period : Int)*z),?_⟩
  have hprod := congrArg (fun t : Int => t*z*(2*(residue : Int)+(period : Int)*z)) hb
  grind

theorem base_two_data : (residue : Int) = 16*(residue/16 : Nat)+3 ∧
    (N : Int) = 32*(N/32 : Nat)+5 ∧ (period : Int) = 16*(period/16 : Nat) := by decide

theorem two_translates (z : Int) :
    squareAtAllPowers (((residue : Int)+period*z)^2-N) 2 := by
  obtain ⟨ha,hn,hw⟩ := base_two_data
  have h : (residue : Int)+(period : Int)*z =
      16*((residue/16 : Nat)+(period/16 : Nat)*z)+3 := by grind
  rw [h, hn]
  exact (signs_mod_sixteen _ _).1

theorem every_block (a : Nat) :
    ∃ m, a ≤ m ∧ m < a+period ∧ m%period = residue :=
  class_hits_block a residue period (by decide) (by decide)

theorem each_forty_two_cell (a len : Nat) (h : (upper-lower+1)/2^42 ≤ len) :
    ∃ m, a ≤ m ∧ m < a+len ∧ m%period = residue := by
  have hw : period ≤ (upper-lower+1)/2^42 := by decide
  obtain ⟨m,hm,hm',hr⟩ := every_block a
  exact ⟨m,hm,by omega,hr⟩

/-- A congruence label in an occupied block gives an actual square at every
power of every certified base. -/
theorem surviving_class (m : Nat) (hr : m%period=residue) :
    squareAtAllPowers ((m : Int)^2-N) 2 ∧
    ∀ e ∈ entries, squareAtAllPowers ((m : Int)^2-N) (e.1 : Int) := by
  have e := Nat.mod_add_div m period
  rw [hr] at e
  have hm : (m : Int) = (residue : Int)+(period : Int)*((m/period : Nat) : Int) := by
    simpa using congrArg Int.ofNat e.symm
  rw [hm]
  exact ⟨two_translates _, fun e he => regular_translates _ e he⟩

theorem occupied_cells (a len : Nat) (h : (upper-lower+1)/2^42 ≤ len) :
    ∃ m, a≤m ∧ m<a+len ∧ squareAtAllPowers ((m : Int)^2-N) 2 ∧
      ∀ e ∈ entries, squareAtAllPowers ((m : Int)^2-N) (e.1 : Int) := by
  obtain ⟨m,ha,hb,hr⟩ := each_forty_two_cell a len h
  obtain ⟨h₂,hodd⟩ := surviving_class m hr
  exact ⟨m,ha,hb,h₂,hodd⟩

theorem rejected_next : (left^2-N)%709 = 440 ∧ (right^2-N)%709 = 101 ∧
    (List.range 709).all (fun y => (y*y)%709 != 440 && (y*y)%709 != 101) = true := by
  set_option maxRecDepth 8000 in decide +kernel

theorem false_depths : (¬ ∃ y : Nat, y*y=left^2-N) ∧ (¬ ∃ y : Nat, y*y=right^2-N) := by
  obtain ⟨hl,hr,hall⟩ := rejected_next
  have exclude (y : Nat) : (y*y)%709 ≠ 440 ∧ (y*y)%709 ≠ 101 := by
    have hm : y%709 ∈ List.range 709 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
    have h := (List.all_eq_true.mp hall) _ hm
    have e := Nat.mul_mod y y 709
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    rw [e]
    exact h
  constructor
  · rintro ⟨y,h⟩
    exact (exclude y).1 (by rw [h,hl])
  · rintro ⟨y,h⟩
    exact (exclude y).2 (by rw [h,hr])

end RSA.ToothCertificate
