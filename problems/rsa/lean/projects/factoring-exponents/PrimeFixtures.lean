import Mathlib.Tactic.NormNum.Prime
import Proth
import Benchmarks

/-! Primary certificates are reduced in the kernel. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace SemiprimeFixtures

namespace Small
theorem p_prime : Nat.Prime p := by norm_num [p]
theorem q_prime : Nat.Prime q := by
  apply SemiprimeProth.primeOfWitness (a:=5) (k:=99801) (e:=1999)
  all_goals decide +kernel
end Small

namespace Near
theorem p_prime : Nat.Prime p := by
  apply SemiprimeProth.primeOfWitness (a:=5) (k:=10055855947456947824680518748654384595619590693189968531252536441195531335238306470905913669719041913610106967771860113076801336873286168019571060661814487) (e:=511)
  all_goals decide +kernel
theorem q_prime : Nat.Prime q := by
  apply SemiprimeProth.primeOfWitness (a:=3) (k:=10055855947456947824680518748654384595619590693189968531252536441195531335238306470905913669719041913610106967771860113076801336873286168019571060661814521) (e:=511)
  all_goals decide +kernel
end Near

namespace Scaled
theorem p_prime : Nat.Prime p := by
  apply SemiprimeProth.primeOfWitness (a:=3) (k:=8379879956214123187233765623878653829688814471247763157248096859869909543556154481415970106599770385826772664572879345041503710046698184944502283371044691) (e:=511)
  all_goals decide +kernel
theorem q_prime : Nat.Prime q := by
  apply SemiprimeProth.primeOfWitness (a:=3) (k:=12569819934321184780850648435817980744533221706871644735872145289804864315334231722123955159899655578740158996859319017562255565070047277416753425056566997) (e:=511)
  all_goals decide +kernel
end Scaled

end SemiprimeFixtures
