import Lean

namespace AwgnCompletion

def CauchyRat (x : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0<ε → ∃ N : Nat, ∀ a b, N≤a → N≤b → x a-x b<ε

def CloseRat (x y : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0<ε → ∃ N : Nat, ∀ n, N≤n →
    x n-y n<ε ∧ y n-x n<ε

theorem close_refl (x : Nat → Rat) : CloseRat x x := by
  intro ε he
  exact ⟨0,fun _ _ => ⟨by grind,by grind⟩⟩

theorem close_symm (x y : Nat → Rat) (h : CloseRat x y) : CloseRat y x := by
  intro ε he
  obtain ⟨N,H⟩ := h ε he
  exact ⟨N, fun n hn => ⟨(H n hn).2,(H n hn).1⟩⟩

theorem close_trans (x y z : Nat → Rat) (h₁ : CloseRat x y) (h₂ : CloseRat y z) :
    CloseRat x z := by
  intro ε he
  have hhalf : 0<ε/2 := by grind
  obtain ⟨N,H⟩ := h₁ (ε/2) hhalf
  obtain ⟨M,J⟩ := h₂ (ε/2) hhalf
  refine ⟨max N M,?_⟩
  intro n h
  have hN := H n (Nat.le_trans (Nat.le_max_left _ _) h)
  have hM := J n (Nat.le_trans (Nat.le_max_right _ _) h)
  grind

theorem cauchy_const (c : Rat) : CauchyRat (fun _ => c) := by
  intro ε he
  exact ⟨0, fun _ _ _ _ => by grind⟩

theorem cauchy_add (x y : Nat → Rat) (hx : CauchyRat x) (hy : CauchyRat y) :
    CauchyRat (fun n => x n+y n) := by
  intro ε he
  have hhalf : 0<ε/2 := by grind
  obtain ⟨N,H⟩ := hx (ε/2) hhalf
  obtain ⟨M,J⟩ := hy (ε/2) hhalf
  refine ⟨max N M,?_⟩
  intro a b ha hb
  have hN := H a b (Nat.le_trans (Nat.le_max_left _ _) ha) (Nat.le_trans (Nat.le_max_left _ _) hb)
  have hM := J a b (Nat.le_trans (Nat.le_max_right _ _) ha) (Nat.le_trans (Nat.le_max_right _ _) hb)
  grind

theorem cauchy_neg (x : Nat → Rat) (hx : CauchyRat x) :
    CauchyRat (fun n => -x n) := by
  intro ε he
  obtain ⟨N,H⟩ := hx ε he
  exact ⟨N, fun a b ha hb => by have h := H b a hb ha; grind⟩

theorem cauchy_of_close (x y : Nat → Rat) (hc : CloseRat x y) (hy : CauchyRat y) :
    CauchyRat x := by
  intro ε he
  have hthird : 0<ε/3 := by grind
  obtain ⟨N,H⟩ := hc (ε/3) hthird
  obtain ⟨M,J⟩ := hy (ε/3) hthird
  refine ⟨max N M,?_⟩
  intro a b ha hb
  have hxa := H a (Nat.le_trans (Nat.le_max_left _ _) ha)
  have hxb := H b (Nat.le_trans (Nat.le_max_left _ _) hb)
  have hyab := J a b (Nat.le_trans (Nat.le_max_right _ _) ha)
    (Nat.le_trans (Nat.le_max_right _ _) hb)
  grind

theorem cauchy_eventual_bound (x : Nat → Rat) (hx : CauchyRat x) :
    ∃ B : Rat, 0<B ∧ ∃ N : Nat, ∀ n, N≤n → -B≤x n ∧ x n≤B := by
  obtain ⟨N,H⟩ := hx 1 (by decide)
  let B : Rat := (if 0≤x N then x N else -x N)+1
  have hb : 0<B := by
    unfold B
    split <;> grind
  refine ⟨B,hb,N,?_⟩
  intro n hn
  have h1 := H n N hn (Nat.le_refl _)
  have h2 := H N n (Nat.le_refl _) hn
  unfold B
  split <;> grind

theorem mul_cap_of_two_sided (a b A B : Rat) (ha : -A≤a ∧ a≤A)
    (hb : -B≤b ∧ b≤B) :
    - (A*B) ≤ a*b ∧ a*b ≤ A*B := by
  have hA : 0≤A := by grind
  have hB : 0≤B := by grind
  by_cases ap : 0≤a
  · by_cases bp : 0≤b
    · have h1 := Rat.mul_le_mul_of_nonneg_right ha.2 bp
      have h2 := Rat.mul_le_mul_of_nonneg_left hb.2 hA
      have h3 := Rat.mul_nonneg ap bp
      have h4 := Rat.mul_nonneg hA hB
      grind
    · have bp' : 0≤-b := by grind
      have hb' : -b≤B := by grind
      have h1 := Rat.mul_le_mul_of_nonneg_right ha.2 bp'
      have h2 := Rat.mul_le_mul_of_nonneg_left hb' hA
      have h3 := Rat.mul_nonneg ap bp'
      have h4 := Rat.mul_nonneg hA hB
      simp only [Rat.mul_neg] at h1 h2 h3
      grind
  · have ap' : 0≤-a := by grind
    have ha' : -a≤A := by grind
    by_cases bp : 0≤b
    · have h1 := Rat.mul_le_mul_of_nonneg_right ha' bp
      have h2 := Rat.mul_le_mul_of_nonneg_left hb.2 hA
      have h3 := Rat.mul_nonneg ap' bp
      have h4 := Rat.mul_nonneg hA hB
      simp only [Rat.neg_mul] at h1 h3
      grind
    · have bp' : 0≤-b := by grind
      have hb' : -b≤B := by grind
      have h1 := Rat.mul_le_mul_of_nonneg_right ha' bp'
      have h2 := Rat.mul_le_mul_of_nonneg_left hb' hA
      have h3 := Rat.mul_nonneg ap' bp'
      have h4 := Rat.mul_nonneg hA hB
      simp only [Rat.mul_neg,Rat.neg_mul] at h1 h2 h3
      grind

theorem cauchy_mul (x y : Nat → Rat) (hx : CauchyRat x) (hy : CauchyRat y) :
    CauchyRat (fun n => x n*y n) := by
  obtain ⟨B,hB,P,HB⟩ := cauchy_eventual_bound x hx
  obtain ⟨D,hD,Q,HD⟩ := cauchy_eventual_bound y hy
  intro ε he
  let δ := ε / (2*(B+D))
  have denpos : 0 < 2*(B+D) := by grind
  have den : 2*(B+D) ≠ 0 := by grind
  have E : δ*(2*(B+D))=ε := Rat.div_mul_cancel den
  have hδ : 0<δ := by
    by_cases H : 0 < δ
    · exact H
    have hn : δ≤0 := by grind
    have h0 := Rat.mul_le_mul_of_nonneg_right hn (Rat.le_of_lt denpos)
    rw [Rat.zero_mul,E] at h0
    grind
  obtain ⟨N,H⟩ := hx δ hδ
  obtain ⟨M,J⟩ := hy δ hδ
  let T := max (max N M) (max P Q)
  refine ⟨T,?_⟩
  intro a b ha hb
  have tnm : max N M ≤ T := Nat.le_max_left _ _
  have tpq : max P Q ≤ T := Nat.le_max_right _ _
  have nT := Nat.le_trans (Nat.le_max_left N M) tnm
  have mT := Nat.le_trans (Nat.le_max_right N M) tnm
  have pT := Nat.le_trans (Nat.le_max_left P Q) tpq
  have qT := Nat.le_trans (Nat.le_max_right P Q) tpq
  have hx1 := H a b (Nat.le_trans nT ha) (Nat.le_trans nT hb)
  have hx2 := H b a (Nat.le_trans nT hb) (Nat.le_trans nT ha)
  have hy1 := J a b (Nat.le_trans mT ha) (Nat.le_trans mT hb)
  have hy2 := J b a (Nat.le_trans mT hb) (Nat.le_trans mT ha)
  have h1 : -(δ)≤x a-x b ∧ x a-x b≤δ := by grind
  have h2 : -(δ)≤y a-y b ∧ y a-y b≤δ := by grind
  have h3 := (mul_cap_of_two_sided (x a) (y a-y b) B δ (HB a (Nat.le_trans pT ha)) h2).2
  have h4 := (mul_cap_of_two_sided (x a-x b) (y b) δ D h1 (HD b (Nat.le_trans qT hb))).2
  have hεhalf : B*δ+δ*D < ε := by grind
  change x a*y a-x b*y b < ε
  grind

theorem close_add (x x' y y' : Nat → Rat) (hx : CloseRat x x') (hy : CloseRat y y') :
    CloseRat (fun n => x n+y n) (fun n => x' n+y' n) := by
  intro ε he
  have hhalf : 0<ε/2 := by grind
  obtain ⟨N,H⟩ := hx (ε/2) hhalf
  obtain ⟨M,J⟩ := hy (ε/2) hhalf
  refine ⟨max N M,?_⟩
  intro n hn
  have hN := H n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hM := J n (Nat.le_trans (Nat.le_max_right _ _) hn)
  grind

theorem close_neg (x y : Nat → Rat) (h : CloseRat x y) :
    CloseRat (fun i => -x i) (fun i => -y i) := by
  intro ε he
  obtain ⟨N,H⟩ := h ε he
  exact ⟨N, fun i hi => by have hh := H i hi; grind⟩

theorem close_mul (x x' y y' : Nat → Rat) (hcx : CauchyRat x) (hcy' : CauchyRat y')
    (hx : CloseRat x x') (hy : CloseRat y y') :
    CloseRat (fun n => x n*y n) (fun n => x' n*y' n) := by
  obtain ⟨B,hB,P,HB⟩ := cauchy_eventual_bound x hcx
  obtain ⟨D,hD,Q,HD⟩ := cauchy_eventual_bound y' hcy'
  intro ε he
  let δ := ε / (2*(B+D))
  have denpos : 0 < 2*(B+D) := by grind
  have den : 2*(B+D) ≠ 0 := by grind
  have E : δ*(2*(B+D))=ε := Rat.div_mul_cancel den
  have hδ : 0<δ := by
    by_cases H : 0 < δ
    · exact H
    have hn : δ≤0 := by grind
    have h0 := Rat.mul_le_mul_of_nonneg_right hn (Rat.le_of_lt denpos)
    rw [Rat.zero_mul,E] at h0
    grind
  obtain ⟨N,H⟩ := hx δ hδ
  obtain ⟨M,J⟩ := hy δ hδ
  let T := max (max N M) (max P Q)
  refine ⟨T,?_⟩
  intro n hn
  have tnm : max N M ≤ T := Nat.le_max_left _ _
  have tpq : max P Q ≤ T := Nat.le_max_right _ _
  have nT := Nat.le_trans (Nat.le_max_left N M) tnm
  have mT := Nat.le_trans (Nat.le_max_right N M) tnm
  have pT := Nat.le_trans (Nat.le_max_left P Q) tpq
  have qT := Nat.le_trans (Nat.le_max_right P Q) tpq
  have h0 := H n (Nat.le_trans nT hn)
  have h' := J n (Nat.le_trans mT hn)
  have h1 : -δ≤x n-x' n ∧ x n-x' n≤δ := by grind
  have h2 : -δ≤y n-y' n ∧ y n-y' n≤δ := by grind
  have h3 := mul_cap_of_two_sided (x n) (y n-y' n) B δ
    (HB n (Nat.le_trans pT hn)) h2
  have h4 := mul_cap_of_two_sided (x n-x' n) (y' n) δ D h1
    (HD n (Nat.le_trans qT hn))
  have hεhalf : B*δ+δ*D < ε := by grind
  change x n*y n-x' n*y' n < ε ∧ x' n*y' n-x n*y n < ε
  grind

abbrev RatCauchySeq := {f : Nat → Rat // CauchyRat f}

def cauchySetoid : Setoid RatCauchySeq where
  r x y := CloseRat x.val y.val
  iseqv :=
    ⟨fun x => close_refl x.val,
      fun h => close_symm _ _ h,
      fun h h' => close_trans _ _ _ h h'⟩

def RatCompletion := Quotient cauchySetoid

def ofRat (a : Rat) : RatCompletion := Quotient.mk cauchySetoid ⟨fun _ => a,cauchy_const a⟩

def add (x y : RatCompletion) : RatCompletion :=
  Quotient.liftOn₂ x y
    (fun a b => Quotient.mk cauchySetoid
      ⟨fun n => a.val n+b.val n, cauchy_add _ _ a.property b.property⟩)
    (fun _ _ _ _ ha hb => Quotient.sound (close_add _ _ _ _ ha hb))

def neg (x : RatCompletion) : RatCompletion :=
  Quotient.liftOn x
    (fun a => Quotient.mk cauchySetoid ⟨fun n => -a.val n,cauchy_neg _ a.property⟩)
    (fun _ _ h => Quotient.sound (close_neg _ _ h))

def mul (x y : RatCompletion) : RatCompletion :=
  Quotient.liftOn₂ x y
    (fun a b => Quotient.mk cauchySetoid
      ⟨fun n => a.val n*b.val n, cauchy_mul _ _ a.property b.property⟩)
    (fun a1 _a2 _b1 b2 ha hb =>
      Quotient.sound (close_mul _ _ _ _ a1.property b2.property ha hb))

theorem rat_injective (a b : Rat) : ofRat a=ofRat b → a=b := by
  intro h
  have hh : CloseRat (fun _ => a) (fun _ => b) := Quotient.exact h
  by_cases he : a=b
  · exact he
  rcases (Rat.le_total : a≤b ∨ b≤a) with c | c
  · have hd : 0<b-a := by grind
    obtain ⟨N,H⟩ := hh (b-a) hd
    have H' := (H N (Nat.le_refl N)).2
    grind
  · have hd : 0<a-b := by grind
    obtain ⟨N,H⟩ := hh (a-b) hd
    have H' := (H N (Nat.le_refl N)).1
    grind

theorem close_of_pointwise {x y : Nat → Rat} (h : ∀ n, x n=y n) : CloseRat x y := by
  have H : x=y := funext h
  subst y
  exact close_refl x

theorem add_assoc (x y z : RatCompletion) : add (add x y) z = add x (add y z) := by
  refine Quotient.inductionOn₃ x y z ?_
  intro a b c
  exact Quotient.sound (close_of_pointwise (fun _ => by grind))

theorem mul_assoc (x y z : RatCompletion) : mul (mul x y) z = mul x (mul y z) := by
  refine Quotient.inductionOn₃ x y z ?_
  intro a b c
  exact Quotient.sound (close_of_pointwise (fun _ => by grind))

theorem add_comm (x y : RatCompletion) : add x y = add y x := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  exact Quotient.sound (close_of_pointwise (fun _ => by grind))

theorem mul_comm (x y : RatCompletion) : mul x y = mul y x := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  exact Quotient.sound (close_of_pointwise (fun _ => by grind))

theorem add_zero (x : RatCompletion) : add x (ofRat 0) = x := by
  refine Quotient.inductionOn x ?_
  intro a
  exact Quotient.sound (close_of_pointwise (fun _ => by grind))

theorem mul_one (x : RatCompletion) : mul x (ofRat 1) = x := by
  refine Quotient.inductionOn x ?_
  intro a
  exact Quotient.sound (close_of_pointwise (fun _ => by grind))

theorem add_inv (x : RatCompletion) : add x (neg x) = ofRat 0 := by
  refine Quotient.inductionOn x ?_
  intro a
  exact Quotient.sound (close_of_pointwise (fun _ => by grind))

theorem distribute (x y z : RatCompletion) : mul x (add y z) = add (mul x y) (mul x z) := by
  refine Quotient.inductionOn₃ x y z ?_
  intro a b c
  exact Quotient.sound (close_of_pointwise (fun _ => by grind))

def Separated (x y : Nat → Rat) : Prop :=
  ∃ δ : Rat, 0<δ ∧ ∃ N : Nat, ∀ n, N≤n → x n+δ≤y n

theorem sep_stable (x x' y y' : Nat → Rat) (hx : CloseRat x x') (hy : CloseRat y y')
    (H : Separated x y) : Separated x' y' := by
  obtain ⟨δ,hδ,N,H⟩ := H
  have hm : 0<δ/3 := by grind
  obtain ⟨P,HP⟩ := hx (δ/3) hm
  obtain ⟨Q,HQ⟩ := hy (δ/3) hm
  let M := max N (max P Q)
  refine ⟨δ/3,hm,M,?_⟩
  intro i hi
  have hN : N≤M := Nat.le_max_left _ _
  have hpq : max P Q≤M := Nat.le_max_right _ _
  have hP := Nat.le_trans (Nat.le_max_left P Q) hpq
  have hQ := Nat.le_trans (Nat.le_max_right P Q) hpq
  have hi0 := H i (Nat.le_trans hN hi)
  have hi1 := HP i (Nat.le_trans hP hi)
  have hi2 := HQ i (Nat.le_trans hQ hi)
  grind

def less (x y : RatCompletion) : Prop :=
  Quotient.liftOn₂ x y (fun a b => Separated a.val b.val)
    (fun a1 b1 a2 b2 ha hb => propext ⟨
      sep_stable a1.val a2.val b1.val b2.val ha hb,
      sep_stable a2.val a1.val b2.val b1.val
        (close_symm _ _ ha) (close_symm _ _ hb)⟩)

theorem sep_irrefl (x : Nat → Rat) : ¬Separated x x := by
  intro H
  obtain ⟨δ,hδ,N,H⟩ := H
  have h := H N (Nat.le_refl _)
  grind

theorem sep_trans (x y z : Nat → Rat) (hxy : Separated x y) (hyz : Separated y z) :
    Separated x z := by
  obtain ⟨δ,hδ,N,H⟩ := hxy
  obtain ⟨η,hη,M,J⟩ := hyz
  refine ⟨δ+η,by grind,max N M,?_⟩
  intro i hi
  have a := H i (Nat.le_trans (Nat.le_max_left _ _) hi)
  have b := J i (Nat.le_trans (Nat.le_max_right _ _) hi)
  grind

theorem close_of_not_sep (x y : Nat → Rat) (hx : CauchyRat x) (hy : CauchyRat y)
    (H : ¬Separated x y) (J : ¬Separated y x) : CloseRat x y := by
  intro ε he
  have hδ : 0<ε/3 := by grind
  obtain ⟨N,Hx⟩ := hx (ε/3) hδ
  obtain ⟨M,Hy⟩ := hy (ε/3) hδ
  refine ⟨max N M,?_⟩
  intro a ha
  constructor
  · by_cases K : x a-y a<ε
    · exact K
    exfalso
    apply J
    refine ⟨ε/3,hδ,max N M,?_⟩
    intro b hb
    have hx' := Hx a b (Nat.le_trans (Nat.le_max_left _ _) ha) (Nat.le_trans (Nat.le_max_left _ _) hb)
    have hy' := Hy b a (Nat.le_trans (Nat.le_max_right _ _) hb) (Nat.le_trans (Nat.le_max_right _ _) ha)
    grind
  · by_cases K : y a-x a<ε
    · exact K
    exfalso
    apply H
    refine ⟨ε/3,hδ,max N M,?_⟩
    intro b hb
    have hy' := Hy a b (Nat.le_trans (Nat.le_max_right _ _) ha) (Nat.le_trans (Nat.le_max_right _ _) hb)
    have hx' := Hx b a (Nat.le_trans (Nat.le_max_left _ _) hb) (Nat.le_trans (Nat.le_max_left _ _) ha)
    grind

theorem less_trichotomy (x y : RatCompletion) : less x y ∨ x=y ∨ less y x := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  by_cases H : Separated a.val b.val
  · exact Or.inl H
  by_cases J : Separated b.val a.val
  · exact Or.inr (Or.inr J)
  exact Or.inr (Or.inl (Quotient.sound (close_of_not_sep _ _ a.property b.property H J)))

end AwgnCompletion

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError "unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
