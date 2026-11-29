import Budget.Direction
import Budget.Geometry

set_option maxRecDepth 200000
set_option maxHeartbeats 60000000
open Budget Budget.Checker


namespace Evidence.Reflection

def N : ℕ := 0x9a6a63f516389a7ad58a9f945e94e7627211bfc0d629114639e315ea7afa674491810d94863b8f208bb8f5faf301c52d96a79dc8e94850e95eb275d920c1528a978247608b170e835416cea32ba33a807a0e1e98aa3b7284eed9f241138b79330cab1d7e9bea80ef165d5ed55518b6e82eb19bd79cee14e07c5501ea1fc1cb87dd288dc64eaf15a2d44603d2cf5636cc4482aac9cf1a89ce2053649d93635bc752a48de5c69dfd6f78e38bac0ed03b6aec90fcd383cca281b8c239f1e0f606ad3d4afa752779eb6b1d4652e35b63b86952eef5804ab2807d2b1bf9c91305f12f26d86e6897c6c0045494b5bccd2abc0b02ae7f7498f7e24a43fd953b6c919b07

def p : ℕ := 0xa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f43a3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001

def q : ℕ := 0xf7109fee89f42a5e227765ba30ee3f03e9b5ff9af041b53d296b5643f7f70ba0e8ce7c20d6c5b1cdac5b232b1e693b7c243f4b490ecca281b8c239f1e0f606ad3d4afa752779eb6b1d4652e35b63b86952eef5804ab2807d2b1bf9c91305f12f26d86e6897c6c0045494b5bccd2abc0b02ae7f7498f7e24a43fd953b6c919b07

theorem product : p*q=N ∧ N.log2+1=2048 ∧ p.log2+1=1024 ∧ q.log2+1=1024 := by decide +kernel

theorem center : N.sqrt+(2*N).sqrt+612=3*p := by decide +kernel

theorem selected : Nat.gcd N (N.sqrt+(2*N).sqrt+612)=p := by decide +kernel

theorem batch : reflectionBatch N=p := by decide +kernel

theorem excluded (a b : ℤ) (positive : 0<b) (small : b≤2^256) :
    2^763 < |a*(p:ℤ)-b*(q:ℤ)| := by
  apply exclude_directions (a₀:=0x101e8a18febba895665c23ca64c0e70c9bccdeb2b2aaa073f307e51b7eb4f665b8) (b₀:=0xa705c005f4f443602832fa5e114ca5ef4d5fe5f4b8252f6e913799d83ddaa48e3) (B:=2^256) _ _ _ _ a b positive small
  · decide +kernel
  · decide +kernel
  · exact ⟨0xfccc1188ad256e62eac5d99b56e9807399f4b39e3a434f32670fc02689a7ddbb3, (-0xa3b6522d166cb2cadb36fd7e8268009559fc569e8898a60ea816ddeed366e89c1), by decide +kernel⟩
  · decide +kernel

end Evidence.Reflection
