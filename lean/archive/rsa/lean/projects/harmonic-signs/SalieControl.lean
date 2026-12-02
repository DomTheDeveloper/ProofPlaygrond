import Std

namespace SalieControl

theorem public_square (N a u h r : Int)
    (h₁ : N ∣ a*u-r*h) (h₂ : N ∣ r^2-1) : N ∣ a^2*u^2-h^2 := by
  obtain ⟨s, hs⟩ := h₁
  obtain ⟨t, ht⟩ := h₂
  refine ⟨s*(a*u+r*h)+t*h^2, ?_⟩
  calc
    a^2*u^2-h^2 = (a*u-r*h)*(a*u+r*h)+(r^2-1)*h^2 := by grind
    _ = _ := by rw [hs, ht]; grind

theorem reciprocal_pair (z w : Int) :
    (z-2)*(w+1)+(z+2)*(w-1) = 2*(z*w-2) ∧
    (z-2)*(w+1)-(z+2)*(w-1) = 2*(z-2*w) := by constructor <;> grind

theorem lower_square_gap (p t : Int) :
    2*p*(2*p-2*t-1) - (2*p-t-1)^2 = 2*p-(t+1)^2 := by grind

theorem upper_square_gap (p t : Int) :
    (2*p-t)^2 - 2*p*(2*p-2*t-1) = 2*p+t^2 := by grind

/-- Left-to-right state is unnecessary: square the current power and shift the exponent. -/
def powLoop (N : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f+1, base, e, acc =>
    if e = 0 then acc else
      powLoop N f (base*base % N) (e/2) (if e%2 = 1 then acc*base%N else acc)

def inverseLoop : Nat → Nat → Nat → Int → Int → Int
  | 0, _, _, s, _ => s
  | f+1, v, w, s, t =>
    if w = 0 then s else inverseLoop f w (v%w) t (s-(v/w : Nat)*t)

/-- Test a convergent with numerator j and denominator d. -/
def testConvergent (N a y j d : Nat) : Option Nat := Id.run do
  let u := Nat.sqrt d
  if u*u ≠ d || d*y ≤ j*N then return none
  let rem := d*y-j*N
  let h := Nat.sqrt rem
  if h*h ≠ rem then return none
  let g := Nat.gcd ((a*u + N - h%N)%N) N
  return if 1 < g ∧ g < N then some g else none

def scan (N a y : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _, _, _, _ => none
  | f+1, v, w, j₀, j₁, d₀, d₁ =>
    if w = 0 then none else
    let c := v/w
    let j := c*j₁+j₀
    let d := c*d₁+d₀
    match testConvergent N a y j d with
    | some g => some g
    | none => scan N a y f w (v%w) j₁ j d₁ d

def mobiusFactor? (N : Nat) : Option Nat := Id.run do
  if N < 3 then return none
  let fuel := 2*Nat.log2 N+8
  let U := Nat.sqrt (2*N)
  let z := powLoop N (Nat.log2 U+2) 2 U 1
  let v := (z+2)%N
  let g := Nat.gcd v N
  if 1 < g then return if g < N then some g else none
  let inv := (inverseLoop fuel N v 0 1 % (N : Int)).toNat
  let a := ((z+N-2)*inv)%N
  let d := Nat.gcd a N
  if 1 < d then return if d < N then some d else none
  let y := a*a%N
  return scan N a y fuel y N 0 1 1 0

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def input : Nat := 18274437622939646457449653469720787928432114304112797122993884418022744248996757787680051887175198027173153355341404503016619429337670617095210896870567873471859059346679095306907310747468446828998328752680845123409825435140609795294378344450795199750710793496615589513145302942588034724863753780044242705222032884902688190310165428191473065214648863108600917816881163571412869664259186809641470876693001685091909509925600496275462515691536483411464225060606076829870139072472356865483686046182800596347348907762538711265028329162281273260454166343604855442248140960688259915656474028455941066812314992967656142797841
def smallPrime : Nat := 95588800659229024708657916599706681338315503190468351105111965421020065347551855397428997973667078699333277521912807338114475297664605109448398102725195290542072642367264617510102092395800200615885485087323940062710425392861285657535970698709517025165640887180830592104295306413477983366772985917886838079489
def largePrime : Nat := 191177601318458049417315833199413362676631006380936702210223930842040130695103710794857995947334157398666555043825614676228950595329210218896796205450390581084145284734529235020204184791600401231770970174647880125420850785722571315071941397419034050331281774361661184208590612826955966733545971835773676157969
def crossedInput : Nat := 21479916339352304357686171236310270832111834254116340282908100375764944714660462001094033773349102269994086459016624032758092425347955574330334699790914959353182438109538665357220554202612416530898216662257374828957635823551539772426800241382849795145029809350626110860276464913177418874041043649750743228242515014486362764037777769477721165197472980386302334100808106321717341895775608054324409289466596553734580485140979287313655803716334830341314964890573430461113010892972380069227901041245842755167263888586197469233953544257266510534880293535578259398045377848723135738187838127948326120044214059483106195274769

theorem control_product : input = smallPrime*largePrime := by decide
theorem control_gap : 2*smallPrime-largePrime = 1009 := by decide
#eval do
  unless mobiusFactor? input == some largePrime do
    throw (IO.userError "constructed control failed")
  IO.println "Constructed 2048-bit control returned its certified factor."
#eval do
  unless (mobiusFactor? crossedInput).isNone do
    throw (IO.userError "unexpected crossed-control split")
  IO.println "Crossed 2048-bit control returned no factor."

#print axioms public_square
#print axioms reciprocal_pair
#print axioms control_product
#print axioms control_gap
end SalieControl
