import OrderedFieldConnectedGram

namespace AwgnFieldProjection

noncomputable section
set_option linter.unusedSectionVars false

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

def swapPivot {n : Nat} (a b i : Fin n) : Fin n :=
  if i=a then b else if i=b then a else i

theorem swap_self {n : Nat} (a b i : Fin n) :
    swapPivot a b (swapPivot a b i)=i := by
  by_cases e : a=b
  · subst b
    by_cases h : i=a <;> simp [swapPivot,h]
  · by_cases ha : i=a
    · subst i
      have hb : b≠a := Ne.symm e
      simp [swapPivot,hb]
    · by_cases hb : i=b
      · subst i
        simp [swapPivot,ha]
      · simp [swapPivot,ha,hb]

theorem sum_swap {n : Nat} (f : Fin n → F) (a b : Fin n) :
    finSum (fun i=>f (swapPivot a b i))=finSum f := by
  have E : (fun i : Fin n => f (swapPivot a b i)) = fun i =>
      f i + (if i=a then f b-f a else 0) + (if i=b then f a-f b else 0) := by
    funext i
    by_cases ha : i=a <;> by_cases hb : i=b <;> simp [swapPivot,ha,hb] <;> grind
  rw [E,finSum_add,finSum_add]
  have H1 := finSum_single (fun _ : Fin n => f b-f a) a
  have H2 := finSum_single (fun _ : Fin n => f a-f b) b
  rw [H1,H2]
  grind

def CoordinateIndependent {m d : Nat} (V : Fin m → Fin d → F) : Prop :=
  ∀ (c : Fin m → F), (∀ j, finSum (fun i=>c i * V i j)=0) → ∀ i, c i=0

theorem coordinateInd_swap {m d : Nat} (V : Fin m → Fin d → F)
    (h : CoordinateIndependent V) (a b : Fin m) :
    CoordinateIndependent (fun i=>V (swapPivot a b i)) := by
  intro c hc i
  let q : Fin m → F := fun j=>c (swapPivot a b j)
  have hq : ∀ j, finSum (fun i=>q i*V i j)=0 := by
    intro j
    rw [←sum_swap (fun i=>q i*V i j) a b]
    simpa [q,swap_self] using hc j
  have hz := h q hq (swapPivot a b i)
  simpa [q,swap_self] using hz

def Reduced {m d : Nat} (V : Fin (m+1) → Fin (d+1) → F) (i : Fin m) (j : Fin d) : F :=
  V i.succ j.succ-(V i.succ 0/V 0 0)*V 0 j.succ

theorem coordinateInd_reduced {m d : Nat} (V : Fin (m+1) → Fin (d+1) → F)
    (h : CoordinateIndependent V) (h0 : V 0 0≠0) :
    CoordinateIndependent (Reduced V) := by
  intro c hc i
  let S := finSum (fun r => c r*V r.succ 0)
  let pivot := -(S/V 0 0)
  let q : Fin (m+1) → F := Fin.cases pivot c
  have hq : ∀ j, finSum (fun r=>q r*V r j)=0 := by
    intro j
    rw [finSum_succ]
    refine Fin.cases ?_ (fun j => ?_) j
    · change pivot*V 0 0+S=0
      show -(S/V 0 0)*V 0 0+S=0
      rw [AwgnFieldToolkit.neg_mul,AwgnFieldToolkit.div_mul_cancel h0]
      grind
    · have Hj := hc j
      unfold Reduced at Hj
      have Hterm : (fun r : Fin m=>c r*(V r.succ j.succ-(V r.succ 0/V 0 0)*V 0 j.succ)) =
          fun r => c r*V r.succ j.succ -
             (V 0 j.succ/(V 0 0))*(c r*V r.succ 0) := by
        funext r
        grind
      rw [Hterm,finSum_sub,finSum_scale] at Hj
      change finSum (fun r=>c r*V r.succ j.succ) -
        (V 0 j.succ/V 0 0)*S=0 at Hj
      change (-(S/V 0 0))*V 0 j.succ+finSum (fun r=>c r*V r.succ j.succ)=0
      grind
  exact h q hq i.succ

theorem ambient_dimension_bound {m d : Nat} (V : Fin m → Fin d → F)
    (h : CoordinateIndependent V) : m≤d := by
  classical
  induction d generalizing m with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      have H := h (fun _=>1) (fun i=> Fin.elim0 i) 0
      exact False.elim (Lean.Grind.Field.zero_ne_one H.symm)
  | succ d ih =>
    cases m with
    | zero => omega
    | succ m =>
      by_cases active : ∃ i, V i 0≠0
      · obtain ⟨j,hj⟩ := active
        let W := fun i=>V (swapPivot 0 j i)
        have hW : CoordinateIndependent W := coordinateInd_swap V h 0 j
        have hj' : W 0 0≠0 := by simpa [W,swapPivot] using hj
        have hred := coordinateInd_reduced W hW hj'
        have hh := ih (Reduced W) hred
        omega
      · let W := fun (i : Fin (m+1)) (j : Fin d) => V i j.succ
        have hW : CoordinateIndependent W := by
          intro c hc i
          apply h c _ i
          intro j
          refine Fin.cases ?_ (fun a=>hc a) j
          have H : ∀ r, V r 0=0 := by
            intro r
            by_cases z : V r 0=0
            · exact z
            · exact False.elim (active ⟨r,z⟩)
          simp [H,AwgnFieldToolkit.mul_zero,finSum_zero]
        have hh := ih W hW
        omega

def coordinates {m d : Nat} (V : Fin m → Fin d → F) (c : Fin m → F) : Fin d → F :=
  fun j=>finSum (fun i=>c i*V i j)

theorem coordinates_scale {m d : Nat} (V : Fin m → Fin d → F) (a : F) (c : Fin m → F) :
    coordinates V (fun i=>a*c i) = fun j=>a*coordinates V c j := by
  funext j
  unfold coordinates
  rw [←finSum_scale]
  congr
  funext i
  grind

theorem basis_spans {n : Nat} (V : Fin n → Fin n → F) (hV : CoordinateIndependent V)
    (x : Fin n → F) : ∃ c : Fin n → F, coordinates V c=x := by
  classical
  by_cases hex : ∃ c : Fin n → F, coordinates V c=x
  · exact hex
  exfalso
  let W : Fin (n+1) → Fin n → F := Fin.cases x V
  have hW : CoordinateIndependent W := by
    intro c hc i
    let tail : Fin n → F := fun j=>c j.succ
    have had : ∀ j, c 0*x j + coordinates V tail j=0 := by
      intro j
      have hj := hc j
      rw [finSum_succ] at hj
      exact hj
    have h0 : c 0=0 := by
      by_cases e : c 0=0
      · exact e
      exfalso
      apply hex
      refine ⟨fun i=> -(c 0)⁻¹ * tail i,?_⟩
      rw [coordinates_scale]
      funext j
      have hj := had j
      have hr : (c 0)⁻¹*(c 0)=1 := by grind
      grind
    have ht : ∀ j, tail j=0 := by
      apply hV tail
      intro j
      have h := had j
      rw [h0,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] at h
      exact h
    exact Fin.cases h0 ht i
  have H := ambient_dimension_bound W hW
  omega

theorem dot_coordinates {m d : Nat} (V : Fin m → Fin d → F)
    (c : Fin m → F) (x : Fin d → F) :
    dot x (coordinates V c) = finSum (fun i=>c i*dot x (V i)) := by
  unfold coordinates dot
  calc
    finSum (fun j=>x j*finSum (fun i=>c i*V i j)) =
        finSum (fun j=>finSum (fun i=>x j*(c i*V i j))) := by
      congr
      funext j
      rw [finSum_scale]
    _ = finSum (fun i=>finSum (fun j=>x j*(c i*V i j))) := finSum_swap _
    _ = finSum (fun i=>c i*finSum (fun j=>x j*V i j)) := by
      congr
      funext i
      rw [←finSum_scale]
      congr
      funext j
      grind

theorem orthogonal_independent {m d : Nat} (V : Fin m → Fin d → F)
    (hn : ∀ i, dot (V i) (V i)≠0)
    (ho : ∀ i j, i≠j → dot (V i) (V j)=0) :
    CoordinateIndependent V := by
  classical
  intro c hc i
  have H : coordinates V c=fun _=>0 := funext hc
  have Hd := dot_coordinates V c (V i)
  rw [H] at Hd
  have hzero : dot (V i) (fun _=>0)=0 := by
    simp [dot,AwgnFieldToolkit.mul_zero,finSum_zero]
  rw [hzero] at Hd
  have hF : (fun j=>c j*dot (V i) (V j)) =
        fun j => if j=i then c j*dot (V i) (V j) else 0 := by
    funext j
    by_cases h : j=i
    · simp [h]
    · simp [h,ho i j (fun e=>h e.symm),AwgnFieldToolkit.mul_zero]
  rw [hF,finSum_single] at Hd
  have Hi := hn i
  by_cases Hc : c i=0
  · exact Hc
  have Hinv : (dot (V i) (V i))⁻¹ * dot (V i) (V i)=1 := by grind
  grind

end

end AwgnFieldProjection

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
