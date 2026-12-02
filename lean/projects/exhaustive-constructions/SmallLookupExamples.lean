import SmallLookup

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
# Optimal bounded bit-query lookup examples

Byline: Dom the Developer

The runtime input is N. The trees explicitly contain an offline factor table.
These results certify finite lookup, not a uniform factoring algorithm.
The universal optimality theorems range over every finite SmallLookup.Tree.
-/

namespace SmallLookupExamples

open SmallLookup

def primeCheck (p : Nat) : Bool :=
  decide (2 ≤ p) &&
    (List.range p).all (fun d => decide (d ≤ 1 ∨ p % d ≠ 0))

def sampleCheck (s : Nat × (Nat × Nat)) : Bool :=
  primeCheck s.2.1 && primeCheck s.2.2 &&
    decide (s.2.1 ≤ s.2.2 ∧ s.2.1 * s.2.2 = s.1)

def samples3 : List (Nat × (Nat × Nat)) :=
  [(4, (2, 2)), (6, (2, 3))]

def tree3 : Tree :=
  (.query 1 (.leaf (2, 2)) (.leaf (2, 3)))

theorem correct3 : Correct tree3 samples3 := by
  unfold Correct
  decide

theorem depth3 : depth tree3 = 1 := by decide
theorem nodes3 : nodes tree3 = 1 := by decide
theorem length3 : samples3.length = 2 := by decide
theorem distinctOutputs3 : (samples3.map Prod.snd).Nodup := by decide
theorem verifiedFactorChecks3 : samples3.all sampleCheck = true := by decide

theorem optimalNodes3 (t : Tree) (hc : Correct t samples3) :
    nodes tree3 ≤ nodes t := by
  have hb := nodes_lower_bound t samples3 hc distinctOutputs3
  rw [length3] at hb
  rw [nodes3]
  omega

theorem optimalDepth3 (t : Tree) (hc : Correct t samples3) :
    depth tree3 ≤ depth t := by
  have hb := depth_lower_bound t samples3 hc distinctOutputs3 0 (by decide)
  rw [depth3]
  omega

#print axioms optimalDepth3
#print axioms optimalNodes3

def samples4 : List (Nat × (Nat × Nat)) :=
  [(4, (2, 2)), (6, (2, 3)), (9, (3, 3)), (10, (2, 5)), (14, (2, 7)), (15, (3, 5))]

def tree4 : Tree :=
  (.query 0 (.query 3 (.query 1 (.leaf (2, 2)) (.leaf (2, 3))) (.query 2 (.leaf (2, 5)) (.leaf (2, 7)))) (.query 1 (.leaf (3, 3)) (.leaf (3, 5))))

theorem correct4 : Correct tree4 samples4 := by
  unfold Correct
  decide

theorem depth4 : depth tree4 = 3 := by decide
theorem nodes4 : nodes tree4 = 5 := by decide
theorem length4 : samples4.length = 6 := by decide
theorem distinctOutputs4 : (samples4.map Prod.snd).Nodup := by decide
theorem verifiedFactorChecks4 : samples4.all sampleCheck = true := by decide

theorem optimalNodes4 (t : Tree) (hc : Correct t samples4) :
    nodes tree4 ≤ nodes t := by
  have hb := nodes_lower_bound t samples4 hc distinctOutputs4
  rw [length4] at hb
  rw [nodes4]
  omega

theorem optimalDepth4 (t : Tree) (hc : Correct t samples4) :
    depth tree4 ≤ depth t := by
  have hb := depth_lower_bound t samples4 hc distinctOutputs4 2 (by decide)
  rw [depth4]
  omega

#print axioms optimalDepth4
#print axioms optimalNodes4

def samples5 : List (Nat × (Nat × Nat)) :=
  [(4, (2, 2)), (6, (2, 3)), (9, (3, 3)), (10, (2, 5)), (14, (2, 7)), (15, (3, 5)), (21, (3, 7)), (22, (2, 11)), (25, (5, 5)), (26, (2, 13))]

def tree5 : Tree :=
  (.query 0 (.query 3 (.query 1 (.leaf (2, 2)) (.query 4 (.leaf (2, 3)) (.leaf (2, 11)))) (.query 2 (.query 4 (.leaf (2, 5)) (.leaf (2, 13))) (.leaf (2, 7)))) (.query 2 (.query 4 (.leaf (3, 3)) (.leaf (5, 5))) (.query 1 (.leaf (3, 7)) (.leaf (3, 5)))))

theorem correct5 : Correct tree5 samples5 := by
  unfold Correct
  decide

theorem depth5 : depth tree5 = 4 := by decide
theorem nodes5 : nodes tree5 = 9 := by decide
theorem length5 : samples5.length = 10 := by decide
theorem distinctOutputs5 : (samples5.map Prod.snd).Nodup := by decide
theorem verifiedFactorChecks5 : samples5.all sampleCheck = true := by decide

theorem optimalNodes5 (t : Tree) (hc : Correct t samples5) :
    nodes tree5 ≤ nodes t := by
  have hb := nodes_lower_bound t samples5 hc distinctOutputs5
  rw [length5] at hb
  rw [nodes5]
  omega

theorem optimalDepth5 (t : Tree) (hc : Correct t samples5) :
    depth tree5 ≤ depth t := by
  have hb := depth_lower_bound t samples5 hc distinctOutputs5 3 (by decide)
  rw [depth5]
  omega

#print axioms optimalDepth5
#print axioms optimalNodes5

def samples6 : List (Nat × (Nat × Nat)) :=
  [(4, (2, 2)), (6, (2, 3)), (9, (3, 3)), (10, (2, 5)), (14, (2, 7)), (15, (3, 5)), (21, (3, 7)), (22, (2, 11)), (25, (5, 5)), (26, (2, 13)), (33, (3, 11)), (34, (2, 17)), (35, (5, 7)), (38, (2, 19)), (39, (3, 13)), (46, (2, 23)), (49, (7, 7)), (51, (3, 17)), (55, (5, 11)), (57, (3, 19)), (58, (2, 29)), (62, (2, 31))]

def tree6 : Tree :=
  (.query 0 (.query 3 (.query 1 (.leaf (2, 2)) (.query 5 (.query 4 (.leaf (2, 3)) (.leaf (2, 11))) (.query 2 (.leaf (2, 17)) (.leaf (2, 19))))) (.query 2 (.query 4 (.leaf (2, 5)) (.query 5 (.leaf (2, 13)) (.leaf (2, 29)))) (.query 4 (.query 5 (.leaf (2, 7)) (.leaf (2, 23))) (.leaf (2, 31))))) (.query 1 (.query 3 (.query 2 (.query 4 (.leaf (3, 11)) (.leaf (7, 7))) (.leaf (3, 7))) (.query 4 (.leaf (3, 3)) (.query 5 (.leaf (5, 5)) (.leaf (3, 19))))) (.query 2 (.query 4 (.leaf (5, 7)) (.leaf (3, 17))) (.query 3 (.query 4 (.leaf (3, 13)) (.leaf (5, 11))) (.leaf (3, 5))))))

theorem correct6 : Correct tree6 samples6 := by
  unfold Correct
  decide

theorem depth6 : depth tree6 = 5 := by decide
theorem nodes6 : nodes tree6 = 21 := by decide
theorem length6 : samples6.length = 22 := by decide
theorem distinctOutputs6 : (samples6.map Prod.snd).Nodup := by decide
theorem verifiedFactorChecks6 : samples6.all sampleCheck = true := by decide

theorem optimalNodes6 (t : Tree) (hc : Correct t samples6) :
    nodes tree6 ≤ nodes t := by
  have hb := nodes_lower_bound t samples6 hc distinctOutputs6
  rw [length6] at hb
  rw [nodes6]
  omega

theorem optimalDepth6 (t : Tree) (hc : Correct t samples6) :
    depth tree6 ≤ depth t := by
  have hb := depth_lower_bound t samples6 hc distinctOutputs6 4 (by decide)
  rw [depth6]
  omega

#print axioms optimalDepth6
#print axioms optimalNodes6

def samples7 : List (Nat × (Nat × Nat)) :=
  [(4, (2, 2)), (6, (2, 3)), (9, (3, 3)), (10, (2, 5)), (14, (2, 7)), (15, (3, 5)), (21, (3, 7)), (22, (2, 11)), (25, (5, 5)), (26, (2, 13)), (33, (3, 11)), (34, (2, 17)), (35, (5, 7)), (38, (2, 19)), (39, (3, 13)), (46, (2, 23)), (49, (7, 7)), (51, (3, 17)), (55, (5, 11)), (57, (3, 19)), (58, (2, 29)), (62, (2, 31)), (65, (5, 13)), (69, (3, 23)), (74, (2, 37)), (77, (7, 11)), (82, (2, 41)), (85, (5, 17)), (86, (2, 43)), (87, (3, 29)), (91, (7, 13)), (93, (3, 31)), (94, (2, 47)), (95, (5, 19)), (106, (2, 53)), (111, (3, 37)), (115, (5, 23)), (118, (2, 59)), (119, (7, 17)), (121, (11, 11)), (122, (2, 61)), (123, (3, 41))]

def tree7 : Tree :=
  (.query 0 (.query 2 (.query 4 (.query 5 (.query 6 (.leaf (2, 5)) (.leaf (2, 37))) (.query 3 (.leaf (2, 17)) (.leaf (2, 53)))) (.query 5 (.query 3 (.leaf (2, 41)) (.leaf (2, 13))) (.query 6 (.leaf (2, 29)) (.leaf (2, 61))))) (.query 3 (.query 4 (.query 1 (.leaf (2, 2)) (.query 5 (.leaf (2, 3)) (.leaf (2, 19)))) (.query 5 (.query 6 (.leaf (2, 11)) (.leaf (2, 43))) (.leaf (2, 59)))) (.query 4 (.query 5 (.leaf (2, 7)) (.leaf (2, 23))) (.query 5 (.leaf (2, 47)) (.leaf (2, 31)))))) (.query 1 (.query 2 (.query 3 (.query 4 (.query 5 (.leaf (5, 13)) (.leaf (3, 11))) (.leaf (7, 7))) (.query 5 (.query 4 (.leaf (3, 3)) (.leaf (5, 5))) (.query 6 (.leaf (3, 19)) (.leaf (11, 11))))) (.query 3 (.query 4 (.leaf (3, 23)) (.query 6 (.leaf (3, 7)) (.leaf (5, 17)))) (.query 4 (.leaf (7, 11)) (.leaf (3, 31))))) (.query 2 (.query 3 (.query 4 (.leaf (5, 7)) (.query 6 (.leaf (3, 17)) (.leaf (5, 23)))) (.query 5 (.leaf (7, 13)) (.leaf (3, 41)))) (.query 3 (.query 6 (.query 4 (.leaf (3, 13)) (.leaf (5, 11))) (.query 5 (.leaf (3, 29)) (.leaf (7, 17)))) (.query 4 (.query 5 (.leaf (3, 5)) (.leaf (3, 37))) (.leaf (5, 19)))))))

theorem correct7 : Correct tree7 samples7 := by
  unfold Correct
  decide

theorem depth7 : depth tree7 = 6 := by decide
theorem nodes7 : nodes tree7 = 41 := by decide
theorem length7 : samples7.length = 42 := by decide
theorem distinctOutputs7 : (samples7.map Prod.snd).Nodup := by decide
theorem verifiedFactorChecks7 : samples7.all sampleCheck = true := by decide

theorem optimalNodes7 (t : Tree) (hc : Correct t samples7) :
    nodes tree7 ≤ nodes t := by
  have hb := nodes_lower_bound t samples7 hc distinctOutputs7
  rw [length7] at hb
  rw [nodes7]
  omega

theorem optimalDepth7 (t : Tree) (hc : Correct t samples7) :
    depth tree7 ≤ depth t := by
  have hb := depth_lower_bound t samples7 hc distinctOutputs7 5 (by decide)
  rw [depth7]
  omega

#print axioms optimalDepth7
#print axioms optimalNodes7

def samples8 : List (Nat × (Nat × Nat)) :=
  [(4, (2, 2)), (6, (2, 3)), (9, (3, 3)), (10, (2, 5)), (14, (2, 7)), (15, (3, 5)), (21, (3, 7)), (22, (2, 11)), (25, (5, 5)), (26, (2, 13)), (33, (3, 11)), (34, (2, 17)), (35, (5, 7)), (38, (2, 19)), (39, (3, 13)), (46, (2, 23)), (49, (7, 7)), (51, (3, 17)), (55, (5, 11)), (57, (3, 19)), (58, (2, 29)), (62, (2, 31)), (65, (5, 13)), (69, (3, 23)), (74, (2, 37)), (77, (7, 11)), (82, (2, 41)), (85, (5, 17)), (86, (2, 43)), (87, (3, 29)), (91, (7, 13)), (93, (3, 31)), (94, (2, 47)), (95, (5, 19)), (106, (2, 53)), (111, (3, 37)), (115, (5, 23)), (118, (2, 59)), (119, (7, 17)), (121, (11, 11)), (122, (2, 61)), (123, (3, 41)), (129, (3, 43)), (133, (7, 19)), (134, (2, 67)), (141, (3, 47)), (142, (2, 71)), (143, (11, 13)), (145, (5, 29)), (146, (2, 73)), (155, (5, 31)), (158, (2, 79)), (159, (3, 53)), (161, (7, 23)), (166, (2, 83)), (169, (13, 13)), (177, (3, 59)), (178, (2, 89)), (183, (3, 61)), (185, (5, 37)), (187, (11, 17)), (194, (2, 97)), (201, (3, 67)), (202, (2, 101)), (203, (7, 29)), (205, (5, 41)), (206, (2, 103)), (209, (11, 19)), (213, (3, 71)), (214, (2, 107)), (215, (5, 43)), (217, (7, 31)), (218, (2, 109)), (219, (3, 73)), (221, (13, 17)), (226, (2, 113)), (235, (5, 47)), (237, (3, 79)), (247, (13, 19)), (249, (3, 83)), (253, (11, 23)), (254, (2, 127))]

def tree8 : Tree :=
  (.query 0 (.query 2 (.query 4 (.query 5 (.query 7 (.query 6 (.leaf (2, 5)) (.leaf (2, 37))) (.query 3 (.leaf (2, 97)) (.leaf (2, 101)))) (.query 3 (.query 6 (.leaf (2, 17)) (.leaf (2, 113))) (.leaf (2, 53)))) (.query 3 (.query 5 (.query 6 (.leaf (2, 73)) (.leaf (2, 41))) (.leaf (2, 89))) (.query 5 (.query 6 (.leaf (2, 13)) (.leaf (2, 109))) (.query 6 (.leaf (2, 29)) (.leaf (2, 61)))))) (.query 3 (.query 4 (.query 1 (.leaf (2, 2)) (.query 5 (.query 7 (.leaf (2, 3)) (.leaf (2, 67))) (.query 7 (.leaf (2, 19)) (.leaf (2, 83))))) (.query 5 (.query 6 (.leaf (2, 11)) (.query 7 (.leaf (2, 43)) (.leaf (2, 107)))) (.leaf (2, 59)))) (.query 4 (.query 7 (.query 5 (.leaf (2, 7)) (.leaf (2, 23))) (.query 6 (.leaf (2, 71)) (.leaf (2, 103)))) (.query 5 (.query 6 (.leaf (2, 79)) (.leaf (2, 47))) (.query 6 (.leaf (2, 31)) (.leaf (2, 127))))))) (.query 2 (.query 6 (.query 3 (.query 4 (.query 7 (.query 1 (.leaf (3, 11)) (.leaf (5, 7))) (.query 5 (.leaf (3, 43)) (.leaf (7, 23)))) (.query 7 (.query 1 (.leaf (7, 7)) (.leaf (3, 17))) (.query 5 (.leaf (5, 29)) (.leaf (3, 59))))) (.query 7 (.query 4 (.leaf (3, 3)) (.query 5 (.leaf (5, 5)) (.leaf (3, 19)))) (.query 1 (.query 4 (.leaf (13, 13)) (.leaf (5, 37))) (.query 5 (.leaf (5, 31)) (.leaf (11, 17)))))) (.query 1 (.query 3 (.query 4 (.leaf (5, 13)) (.leaf (11, 19))) (.query 5 (.query 4 (.leaf (3, 67)) (.leaf (7, 31))) (.query 7 (.leaf (11, 11)) (.leaf (3, 83))))) (.query 4 (.query 5 (.leaf (7, 29)) (.leaf (5, 47))) (.query 5 (.query 7 (.leaf (7, 13)) (.leaf (3, 73))) (.query 3 (.leaf (5, 23)) (.leaf (3, 41))))))) (.query 1 (.query 4 (.query 6 (.query 3 (.leaf (7, 19)) (.leaf (3, 47))) (.query 7 (.query 3 (.leaf (3, 23)) (.leaf (7, 11))) (.query 5 (.leaf (5, 41)) (.leaf (3, 79))))) (.query 3 (.query 6 (.leaf (3, 7)) (.query 7 (.leaf (5, 17)) (.leaf (3, 71)))) (.query 5 (.query 7 (.leaf (3, 31)) (.leaf (13, 17))) (.leaf (11, 23))))) (.query 3 (.query 6 (.query 4 (.leaf (3, 13)) (.query 7 (.leaf (5, 11)) (.leaf (3, 61)))) (.query 5 (.query 7 (.leaf (3, 29)) (.leaf (5, 43))) (.query 7 (.leaf (7, 17)) (.leaf (13, 19))))) (.query 4 (.query 5 (.query 7 (.leaf (3, 5)) (.leaf (11, 13))) (.leaf (3, 37))) (.query 6 (.leaf (3, 53)) (.leaf (5, 19))))))))

theorem correct8 : Correct tree8 samples8 := by
  unfold Correct
  decide

theorem depth8 : depth tree8 = 7 := by decide
theorem nodes8 : nodes tree8 = 81 := by decide
theorem length8 : samples8.length = 82 := by decide
theorem distinctOutputs8 : (samples8.map Prod.snd).Nodup := by decide
theorem verifiedFactorChecks8 : samples8.all sampleCheck = true := by decide

theorem optimalNodes8 (t : Tree) (hc : Correct t samples8) :
    nodes tree8 ≤ nodes t := by
  have hb := nodes_lower_bound t samples8 hc distinctOutputs8
  rw [length8] at hb
  rw [nodes8]
  omega

theorem optimalDepth8 (t : Tree) (hc : Correct t samples8) :
    depth tree8 ≤ depth t := by
  have hb := depth_lower_bound t samples8 hc distinctOutputs8 6 (by decide)
  rw [depth8]
  omega

#print axioms optimalDepth8
#print axioms optimalNodes8

end SmallLookupExamples
