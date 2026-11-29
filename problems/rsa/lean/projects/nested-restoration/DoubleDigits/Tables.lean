module

public import DoubleDigits.Marked

@[expose] public section

namespace DoubleDigits
open BinaryMultiplication

/-- A local constraint checks a table on a fixed number of ports. Repeated wires are legal. -/
structure Tables (V G J : Type) where
  wire : G → J → V
  ok : G → (J → Bool) → Prop

namespace Tables
variable {V G J : Type} (S : Tables V G J)

abbrev Model := {a : V → Bool // ∀ g, S.ok g (fun j => a (S.wire g j))}
abbrev Block (_ : Tables V G J) := V ⊕ G
def Domain : S.Block → Type
  | .inl _ => Bool
  | .inr g => {t : J → Bool // S.ok g t}

abbrev Column := (b : S.Block) × S.Domain b
abbrev Row := S.Block ⊕ (G × J)
abbrev Section := (b : S.Block) → S.Domain b

def port (g : G) (j : J) : S.Column → Prop
  | ⟨.inl v,b⟩ => v = S.wire g j ∧ b = true
  | ⟨.inr k,t⟩ => k = g ∧ t.val j = false

def incident : S.Row → S.Column → Prop
  | .inl b,c => c.1 = b
  | .inr (g,j),c => S.port g j c

def Valid (p : S.Column → Bool) : Prop :=
  ∀ r, ∃! c, p c = true ∧ S.incident r c

def Consistent (q : S.Section) : Prop :=
  ∀ g j, q (.inl (S.wire g j)) = (q (.inr g)).val j

noncomputable def pick (q : S.Section) (c : S.Column) : Bool := by
  classical
  exact decide (c.2 = q c.1)

theorem firstRow (p : S.Column → Bool) (b : S.Block) :
    (∃! c, p c = true ∧ c.1 = b) ↔ ∃! d : S.Domain b, p ⟨b,d⟩ = true := by
  constructor
  · rintro ⟨⟨k,d⟩,⟨hp,he⟩,hu⟩
    change k=b at he
    subst k
    exact ⟨d,hp,fun d' hd => sigma_mk_injective (hu ⟨b,d'⟩ ⟨hd,rfl⟩)⟩
  · rintro ⟨d,hd,hu⟩
    refine ⟨⟨b,d⟩,⟨hd,rfl⟩,?_⟩
    rintro ⟨k,e⟩ ⟨ha,he⟩
    change k=b at he
    subst k
    exact congrArg (Sigma.mk b) (hu e ha)

theorem selected_port (q : S.Section) (g : G) (j : J) (c : S.Column) :
    S.pick q c = true ∧ S.port g j c ↔
    (c = ⟨.inl (S.wire g j),q _⟩ ∧ q (.inl (S.wire g j)) = true) ∨
    (c = ⟨.inr g,q _⟩ ∧ (q (.inr g)).val j = false) := by
  constructor
  · rcases c with ⟨v | k,d⟩
    · rintro ⟨ha,he,hb⟩
      subst v
      have hd : d=q (.inl (S.wire g j)) := by simpa [pick] using ha
      exact Or.inl ⟨congrArg (Sigma.mk _) hd,hd.symm.trans hb⟩
    · rintro ⟨ha,he,hb⟩
      subst k
      have hd : d=q (.inr g) := by simpa [pick] using ha
      subst d
      exact Or.inr ⟨rfl,hb⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact ⟨by simp [pick],rfl,h⟩
    · exact ⟨by simp [pick],rfl,h⟩

private theorem singleOfTwo {A : Type} (a b : A) (h : a ≠ b) (x y : Bool) :
    (∃! z, (z=a ∧ x=true) ∨ (z=b ∧ y=false)) ↔ x=y := by
  cases x <;> cases y <;> simp [ExistsUnique]
  grind

theorem pick_valid (q : S.Section) : S.Valid (S.pick q) ↔ S.Consistent q := by
  have checks (g : G) (j : J) :
      (∃! c, S.pick q c=true ∧ S.port g j c) ↔
       q (.inl (S.wire g j)) = (q (.inr g)).val j := by
    simp only [S.selected_port]
    apply singleOfTwo
    intro h
    have he := congrArg Sigma.fst h
    contradiction
  constructor
  · intro hp g j
    exact (checks g j).mp (hp (.inr (g,j)))
  · intro h r
    rcases r with b|⟨g,j⟩
    · apply (S.firstRow _ b).mpr
      exact ⟨q b,by simp [pick],fun d hd => by simpa [pick] using hd⟩
    · exact (checks g j).mpr (h g j)

noncomputable def extract (p : S.Column → Bool) (h : S.Valid p) (b : S.Block) : S.Domain b :=
  Classical.choose ((S.firstRow p b).mp (h (.inl b))).exists

theorem extract_hit (p : S.Column → Bool) (h : S.Valid p) (b : S.Block) :
    p ⟨b,S.extract p h b⟩ = true :=
  Classical.choose_spec ((S.firstRow p b).mp (h (.inl b))).exists

theorem pick_extract (p : S.Column → Bool) (h : S.Valid p) : S.pick (S.extract p h) = p := by
  funext c
  rcases c with ⟨b,d⟩
  apply Bool.eq_iff_iff.mpr
  simp only [pick,decide_eq_true_eq]
  constructor
  · rintro rfl
    exact S.extract_hit p h b
  · intro hd
    exact ((S.firstRow p b).mp (h (.inl b))).unique hd (S.extract_hit p h b)

theorem pick_injective : Function.Injective S.pick := by
  intro x y h
  funext b
  have ht : S.pick y ⟨b,x b⟩ = true := by rw [← h]; simp [pick]
  simpa [pick] using ht

noncomputable def sectionEquiv : {q : S.Section // S.Consistent q} ≃ {p // S.Valid p} where
  toFun q := ⟨S.pick q.val,(S.pick_valid _).mpr q.property⟩
  invFun p := ⟨S.extract p.val p.property,(S.pick_valid _).mp (by
    rw [S.pick_extract]; exact p.property)⟩
  left_inv q := Subtype.ext (S.pick_injective (S.pick_extract _ ((S.pick_valid _).mpr q.property)))
  right_inv p := Subtype.ext (S.pick_extract _ p.property)

def tabulate (a : S.Model) : S.Section
  | .inl v => a.val v
  | .inr g => ⟨fun j => a.val (S.wire g j),a.property g⟩

def modelEquiv : S.Model ≃ {q : S.Section // S.Consistent q} where
  toFun a := ⟨S.tabulate a,fun _ _ => rfl⟩
  invFun q := ⟨fun v => q.val (.inl v),fun g => by
    have he : (fun j => q.val (.inl (S.wire g j))) = (q.val (.inr g)).val :=
      funext (q.property g)
    rw [he]
    exact (q.val (.inr g)).property⟩
  left_inv a := Subtype.ext rfl
  right_inv q := by
    apply Subtype.ext
    funext b
    cases b with
    | inl v => rfl
    | inr g => exact Subtype.ext (funext (q.property g))

noncomputable def asIncidence {m n : ℕ} (rows : S.Row ≃ Fin m) (cols : S.Column ≃ Fin n) :
    Fin m → Fin n → Bool := by
  classical
  exact fun i j => decide (S.incident (rows.symm i) (cols.symm j))

noncomputable def instanceOf {m n : ℕ} (rows : S.Row ≃ Fin m) (cols : S.Column ≃ Fin n) :=
  dense (S.asIncidence rows cols)

theorem reindex_valid {m n : ℕ} (rows : S.Row ≃ Fin m) (cols : S.Column ≃ Fin n)
    (p : S.Column → Bool) :
    IsCover (S.instanceOf rows cols) (fun j => p (cols.symm j)) ↔ S.Valid p := by
  refine (dense_cover (S.asIncidence rows cols) (fun j : Fin n => p (cols.symm j))).trans ?_
  simp only [asIncidence,decide_eq_true_eq]
  constructor
  · intro h r
    have hu := h (rows r)
    simp only [rows.symm_apply_apply] at hu
    obtain ⟨j,hj,uj⟩ := hu
    refine ⟨cols.symm j,hj,fun c hc => ?_⟩
    apply cols.injective
    simpa using uj (cols c) (by simpa using hc)
  · intro h i
    obtain ⟨c,hc,uc⟩ := h (rows.symm i)
    refine ⟨cols c,by simpa using hc,fun j hj => ?_⟩
    apply cols.symm.injective
    simpa using uc (cols.symm j) hj

noncomputable def indexEquiv {m n : ℕ} (rows : S.Row ≃ Fin m) (cols : S.Column ≃ Fin n) :
    {p // S.Valid p} ≃ CoverWitness (S.instanceOf rows cols) where
  toFun p := ⟨fun j => p.val (cols.symm j),(S.reindex_valid rows cols p.val).mpr p.property⟩
  invFun x := ⟨fun c => x.val (cols c),(S.reindex_valid rows cols _).mp (by
    have hfun : (fun j : Fin n => x.val (cols (cols.symm j))) = x.val :=
      funext (fun j => congrArg x.val (cols.apply_symm_apply j))
    exact Eq.mpr (congrArg (fun f : Fin n → Bool => IsCover (S.instanceOf rows cols) f) hfun) x.property)⟩
  left_inv p := Subtype.ext (by funext c; exact congrArg p.val (cols.symm_apply_apply c))
  right_inv x := by
    exact Subtype.ext (show (fun j : Fin n => x.val (cols (cols.symm j))) = x.val from
      funext (fun j => congrArg x.val (cols.apply_symm_apply j)))

noncomputable def coverEquiv {m n : ℕ} (rows : S.Row ≃ Fin m) (cols : S.Column ≃ Fin n) :
    S.Model ≃ CoverWitness (S.instanceOf rows cols) :=
  S.modelEquiv.trans (S.sectionEquiv.trans (S.indexEquiv rows cols))

def positive (v : V) : S.Column := ⟨.inl v,true⟩

theorem positive_bit {m n : ℕ} (rows : S.Row ≃ Fin m) (cols : S.Column ≃ Fin n)
    (a : S.Model) (v : V) :
    (S.coverEquiv rows cols a).val (cols (S.positive v)) = a.val v := by
  change S.pick (S.tabulate a) (cols.symm (cols (S.positive v))) = a.val v
  rw [cols.symm_apply_apply]
  apply Bool.eq_iff_iff.mpr
  simp only [pick,decide_eq_true_eq]
  change (true = a.val v) ↔ a.val v = true
  exact eq_comm

end Tables
end DoubleDigits
