module
public import Mathlib.Tactic.Ring
public section
namespace PascalInformation.Balanced

set_option maxRecDepth 120000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 16384

@[expose] def lgUp (x : Nat) := (x^128-1).log2+1
/-- The logarithm uses a 24-bit, downward-rounded mantissa. -/
@[expose] def lgLow (x : Nat) :=
  let e := x.log2-23
  128*e+((x/2^e)^128).log2

@[expose] def step (high : Nat) (state : Nat × Bool) (row : Nat × Nat × Nat) : Nat × Bool :=
  let d := 8192
  let m := row.1
  let c := row.2.1
  let e := row.2.2
  let x := c*2^e
  let cost := 128*(2*d*13+d*(d-1))+2*m*(m+1)*high+2*d*(d-1)*(lgUp c+128*e)
  (state.1+1155*2^498*(2*x+1), state.2 && decide (0<m ∧ m≤d ∧ 256≤c ∧ c<512 ∧ cost<4*d*m*lgLow state.1))

@[expose] def verify (j lower upper : Nat) (rows : List (Nat × Nat × Nat)) : Bool :=
  let lo := (32+j)*2^2042
  let hi := (33+j)*2^2042
  let (last,ok) := rows.foldl (step (lgUp (33+j)+128*2042)) (lower,true)
  ok && decide (j<32 ∧ 2*lower^2≤lo ∧ hi≤upper^2 ∧ upper≤last ∧ rows.length=4)

@[expose] def bin0 := verify 0 (8388608*2^1000) (12047222*2^1000) [(4093,407,502),(4094,452,502),(4095,503,502),(4095,279,503)]
private theorem checked0 : bin0 = true := by decide

@[expose] def bin1 := verify 1 (8518671*2^1000) (12228393*2^1000) [(4093,407,502),(4094,454,502),(4095,503,502),(4095,279,503)]
private theorem checked1 : bin1 = true := by decide

@[expose] def bin2 := verify 2 (8646779*2^1000) (12406919*2^1000) [(4093,412,502),(4094,456,502),(4095,509,502),(4095,282,503)]
private theorem checked2 : bin2 = true := by decide

@[expose] def bin3 := verify 3 (8773016*2^1000) (12582912*2^1000) [(4093,416,502),(4094,461,502),(4095,256,503),(4095,283,503)]
private theorem checked3 : bin3 = true := by decide

@[expose] def bin4 := verify 4 (8897462*2^1000) (12756478*2^1000) [(4093,419,502),(4094,464,502),(4095,257,503),(4095,286,503)]
private theorem checked4 : bin4 = true := by decide

@[expose] def bin5 := verify 5 (9020191*2^1000) (12927714*2^1000) [(4093,421,502),(4094,466,502),(4095,258,503),(4095,286,503)]
private theorem checked5 : bin5 = true := by decide

@[expose] def bin6 := verify 6 (9141273*2^1000) (13096711*2^1000) [(4093,423,502),(4094,469,502),(4095,260,503),(4095,288,503)]
private theorem checked6 : bin6 = true := by decide

@[expose] def bin7 := verify 7 (9260772*2^1000) (13263554*2^1000) [(4093,428,502),(4094,472,502),(4095,261,503),(4095,289,503)]
private theorem checked7 : bin7 = true := by decide

@[expose] def bin8 := verify 8 (9378748*2^1000) (13428325*2^1000) [(4093,430,502),(4094,477,502),(4095,263,503),(4095,291,503)]
private theorem checked8 : bin8 = true := by decide

@[expose] def bin9 := verify 9 (9495259*2^1000) (13591099*2^1000) [(4093,432,502),(4094,479,502),(4095,264,503),(4095,293,503)]
private theorem checked9 : bin9 = true := by decide

@[expose] def bin10 := verify 10 (9610357*2^1000) (13751946*2^1000) [(4093,437,502),(4094,482,502),(4095,265,503),(4095,294,503)]
private theorem checked10 : bin10 = true := by decide

@[expose] def bin11 := verify 11 (9724093*2^1000) (13910933*2^1000) [(4093,439,502),(4094,485,502),(4095,267,503),(4095,296,503)]
private theorem checked11 : bin11 = true := by decide

@[expose] def bin12 := verify 12 (9836514*2^1000) (14068124*2^1000) [(4093,442,502),(4094,487,502),(4095,268,503),(4095,297,503)]
private theorem checked12 : bin12 = true := by decide

@[expose] def bin13 := verify 13 (9947665*2^1000) (14223577*2^1000) [(4093,442,502),(4094,487,502),(4095,268,503),(4095,296,503)]
private theorem checked13 : bin13 = true := by decide

@[expose] def bin14 := verify 14 (10057587*2^1000) (14377350*2^1000) [(4093,447,502),(4094,492,502),(4095,271,503),(4095,299,503)]
private theorem checked14 : bin14 = true := by decide

@[expose] def bin15 := verify 15 (10166321*2^1000) (14529496*2^1000) [(4093,449,502),(4094,495,502),(4095,273,503),(4095,301,503)]
private theorem checked15 : bin15 = true := by decide

@[expose] def bin16 := verify 16 (10273904*2^1000) (14680064*2^1000) [(4093,452,502),(4094,498,502),(4095,274,503),(4095,302,503)]
private theorem checked16 : bin16 = true := by decide

@[expose] def bin17 := verify 17 (10380372*2^1000) (14829105*2^1000) [(4093,454,502),(4094,501,502),(4095,274,503),(4095,302,503)]
private theorem checked17 : bin17 = true := by decide

@[expose] def bin18 := verify 18 (10485760*2^1000) (14976661*2^1000) [(4093,456,502),(4094,501,502),(4095,276,503),(4095,304,503)]
private theorem checked18 : bin18 = true := by decide

@[expose] def bin19 := verify 19 (10590098*2^1000) (15122779*2^1000) [(4093,459,502),(4094,503,502),(4095,277,503),(4095,304,503)]
private theorem checked19 : bin19 = true := by decide

@[expose] def bin20 := verify 20 (10693418*2^1000) (15267498*2^1000) [(4093,459,502),(4094,506,502),(4094,277,503),(4095,306,503)]
private theorem checked20 : bin20 = true := by decide

@[expose] def bin21 := verify 21 (10795750*2^1000) (15410857*2^1000) [(4093,461,502),(4094,506,502),(4095,279,503),(4095,306,503)]
private theorem checked21 : bin21 = true := by decide

@[expose] def bin22 := verify 22 (10897121*2^1000) (15552896*2^1000) [(4093,464,502),(4094,509,502),(4094,279,503),(4095,307,503)]
private theorem checked22 : bin22 = true := by decide

@[expose] def bin23 := verify 23 (10997557*2^1000) (15693649*2^1000) [(4093,466,502),(4094,256,503),(4094,280,503),(4095,307,503)]
private theorem checked23 : bin23 = true := by decide

@[expose] def bin24 := verify 24 (11097085*2^1000) (15833151*2^1000) [(4093,469,502),(4094,257,503),(4095,283,503),(4095,311,503)]
private theorem checked24 : bin24 = true := by decide

@[expose] def bin25 := verify 25 (11195728*2^1000) (15971434*2^1000) [(4093,472,502),(4094,258,503),(4094,283,503),(4095,311,503)]
private theorem checked25 : bin25 = true := by decide

@[expose] def bin26 := verify 26 (11293509*2^1000) (16108531*2^1000) [(4093,472,502),(4094,258,503),(4094,283,503),(4095,311,503)]
private theorem checked26 : bin26 = true := by decide

@[expose] def bin27 := verify 27 (11390450*2^1000) (16244470*2^1000) [(4093,474,502),(4094,260,503),(4094,285,503),(4095,312,503)]
private theorem checked27 : bin27 = true := by decide

@[expose] def bin28 := verify 28 (11486574*2^1000) (16379281*2^1000) [(4093,477,502),(4094,260,503),(4094,285,503),(4095,312,503)]
private theorem checked28 : bin28 = true := by decide

@[expose] def bin29 := verify 29 (11581900*2^1000) (16512992*2^1000) [(4093,479,502),(4094,263,503),(4094,288,503),(4095,316,503)]
private theorem checked29 : bin29 = true := by decide

@[expose] def bin30 := verify 30 (11676448*2^1000) (16645628*2^1000) [(4093,482,502),(4094,263,503),(4094,288,503),(4095,316,503)]
private theorem checked30 : bin30 = true := by decide

@[expose] def bin31 := verify 31 (11770236*2^1000) (16777216*2^1000) [(4093,482,502),(4094,264,503),(4094,288,503),(4095,316,503)]
private theorem checked31 : bin31 = true := by decide

theorem allBalancedBins : bin0 = true ∧ bin1 = true ∧ bin2 = true ∧ bin3 = true ∧ bin4 = true ∧ bin5 = true ∧ bin6 = true ∧ bin7 = true ∧ bin8 = true ∧ bin9 = true ∧ bin10 = true ∧ bin11 = true ∧ bin12 = true ∧ bin13 = true ∧ bin14 = true ∧ bin15 = true ∧ bin16 = true ∧ bin17 = true ∧ bin18 = true ∧ bin19 = true ∧ bin20 = true ∧ bin21 = true ∧ bin22 = true ∧ bin23 = true ∧ bin24 = true ∧ bin25 = true ∧ bin26 = true ∧ bin27 = true ∧ bin28 = true ∧ bin29 = true ∧ bin30 = true ∧ bin31 = true := by
  rw [checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, checked14, checked15, checked16, checked17, checked18, checked19, checked20, checked21, checked22, checked23, checked24, checked25, checked26, checked27, checked28, checked29, checked30, checked31]
  decide

#print axioms PascalInformation.Balanced.allBalancedBins
end PascalInformation.Balanced

