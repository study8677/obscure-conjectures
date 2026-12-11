import AWGNFourteenthHeightEightThreeGuardCircuitSplit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.height_eight_three_guard_first_classification {m n f h a : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=2) (hb : B.b=3) (hh : h=8)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (I : Fin (a+1)→Fin (B.q+(B.b+f))) (Ii : Function.Injective I) (c : Fin (a+1)→R) (cp : ∀ i,0<c i) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R := Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
    let g : Fin (B.q+(B.b+f))→R := Fin.addCases (fun i=>(P.cov i).pk.weight)
      (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    (∀ i,g (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0)  →
    OneMacroTerminalSevenResidual base Z B.F (f+1) ∨
    ∃ (i j : Fin B.q) (u : Fin B.b→R),i≠j ∧ (P.cov i).pk.weight=0 ∧
      (∀ k,0≤u k) ∧ (∃ k,0<u k) ∧
      (P.cov i).pk.val=(fun p=> -(coordinates (fun k=>v (B.D k)) u p)) ∧
      (∀ k,0<u k→dot (v (B.D k)) (P.cov j).pk.val=0) ∧
      (∀ k,0<u k→∀ f,dot (v (B.D k)) (y f)=0) ∧
      (∀ k j,0<u k→u j=0→dot (v (B.D k)) (v (B.D j))=0) := by
  intro V g Iz cz bas ort
  classical
  let w := extendRegularWeight I c
  obtain ⟨w0,wz,W,wo,wb⟩ := positive_circuit_weight_view V I Ii c cp cz bas ort
  let X (j : Fin B.q) := Fin.castAdd (B.b+f) j
  let D (j : Fin B.b) := Fin.natAdd B.q (Fin.castAdd f j)
  let F (j : Fin f) := Fin.natAdd B.q (Fin.natAdd B.b j)
  have zF j : w (F j)=0 := by
    apply extend_regular_weight_at_inactive
    intro i h
    have e := Iz i
    rw [h] at e
    simp only [g,F,Fin.addCases_right] at e
    grind only
  have mx j (p : 0<w (X j)) : (P.cov j).pk.weight=0 := by
    obtain ⟨k,h⟩ := (W _).1 p
    simpa only [h,g,X,Fin.addCases_left] using Iz k
  let u := fun j=>w (D j)
  let A : Fin 2→Fin B.q := Fin.cast hq.symm
  have ab : A 0≠A 1 := by
    intro h;exact Nat.noConfusion (congrArg (fun i : Fin B.q=>i.val) h)
  have mass p : w (X (A 0))*(P.cov (A 0)).pk.val p+w (X (A 1))*(P.cov (A 1)).pk.val p+
      coordinates (fun j=>v (B.D j)) u p=0 := by
    have h := congrFun wz p
    unfold coordinates at h
    rw [AwgnFieldProjection.finSum_partition (m:=B.q) (k:=B.b+f),
      AwgnFieldProjection.finSum_partition (m:=B.b) (k:=f)] at h
    change finSum (fun i=>w (X i)*V (X i) p)+(finSum (fun i=>w (D i)*V (D i) p)+finSum (fun j=>w (F j)*V (F j) p))=0 at h
    simp only [V,X,D,Fin.addCases_left,Fin.addCases_right,zF,
      AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at h
    have H : finSum (fun i : Fin B.q=>w (X i)*(P.cov i).pk.val p)=
        w (X (A 0))*(P.cov (A 0)).pk.val p+w (X (A 1))*(P.cov (A 1)).pk.val p := by
      rw [←finSum_cast_real hq.symm]
      simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      rfl
    rw [H] at h
    exact h
  have fst := w0 (X (A 0))
  have snd := w0 (X (A 1))
  have gr0 j := w0 (D j)
  have vf j : V (F j)=y j := by simp only [V,F,Fin.addCases_right]
  have vx j : V (X j)=(P.cov j).pk.val := by simp only [V,X,Fin.addCases_left]
  have vd j : V (D j)=v (B.D j) := by simp only [V,D,Fin.addCases_right,Fin.addCases_left]

  have total (j : Fin B.q) : j=A 0 ∨ j=A 1 := by
    have e : Fin.cast hq j=0 ∨ Fin.cast hq j=1 := (show ∀ j : Fin 2,j=0 ∨ j=1 by decide) _
    exact e.imp (fun e=>Fin.ext (congrArg (fun k : Fin 2=>k.val) e))
      (fun e=>Fin.ext (congrArg (fun k : Fin 2=>k.val) e))
  have guard_exists (i : Fin B.q) (p : 0<w (X i)) (j : Fin B.q) (jz : w (X j)=0)
      (mass : ∀ t,w (X i)*(P.cov i).pk.val t+coordinates (fun k=>v (B.D k)) u t=0) :
      ∃ (u' : Fin B.b→R),(∀ k,0≤u' k) ∧ (∃ k,0<u' k) ∧
        (P.cov i).pk.val=(fun t=> -(coordinates (fun k=>v (B.D k)) u' t)) ∧
        (∀ k,0<u' k→dot (v (B.D k)) (P.cov j).pk.val=0) ∧
        (∀ k,0<u' k→∀ f,dot (v (B.D k)) (y f)=0) ∧
        (∀ k l,0<u' k→u' l=0→dot (v (B.D k)) (v (B.D l))=0) := by
    let q := (1:R)/w (X i)
    have qp : 0<q := inverse_positive_of_positive _ p
    let u' := fun k=>q*u k
    have e k : 0<u' k ↔ 0<u k := by
      constructor
      · intro h
        have h0 := gr0 k
        have e : u' k=q*u k := rfl
        by_cases z : u k=0
        · rw [e,z,AwgnFieldToolkit.mul_zero] at h
          grind only
        · grind only
      · exact fun h=>AwgnFieldToolkit.mul_pos qp h
    have uz k : u' k=0→u k=0 := by
      intro h
      have n := gr0 k
      apply Classical.byContradiction
      intro E
      have b : 0<u k := by grind only
      have t := (e k).2 b
      rw [h] at t
      grind only
    have expr : (P.cov i).pk.val=(fun t=> -(coordinates (fun k=>v (B.D k)) u' t)) := by
      funext t
      have T := congrArg (fun x:R=>q*x) (mass t)
      have Q : q*w (X i)=1 := AwgnFieldToolkit.div_mul_cancel (a:=(1:R))
        (show w (X i)≠0 by grind only)
      rw [AwgnFieldProjection.coordinates_scale]
      grind only
    have act : ∃ k,0<u' k := by
      apply Classical.byContradiction
      intro no
      have all k : u' k=0 := by
        have z := AwgnFieldToolkit.mul_nonneg (le_of_lt qp) (gr0 k)
        change 0≤u' k at z
        have N : ¬0<u' k := fun h=>no ⟨k,h⟩
        grind only
      have zero : (P.cov i).pk.val=(fun _=>0) := by
        rw [expr,funext all]
        funext t
        simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero]
        grind only
      obtain ⟨t,nt⟩ := physical_covering_val_nonzero_of_weight_zero (P.cov i).pk (mx i p)
      rw [zero] at nt
      exact nt rfl
    refine ⟨u',fun k=>AwgnFieldToolkit.mul_nonneg (le_of_lt qp) (gr0 k),act,expr,?_,?_,?_⟩
    · intro k kp
      simpa only [vd,vx] using wo (D k) (X j) ((e k).1 kp) jz
    · intro k kp l
      simpa only [vd,vf] using wo (D k) (F l) ((e k).1 kp) (zF l)
    · intro k l kp lz
      simpa only [vd] using wo (D k) (D l) ((e k).1 kp) (uz l lz)
  by_cases P₀ : 0<w (X (A 0))
  · by_cases P₁ : 0<w (X (A 1))
    · exact Or.inl (B.height_eight_three_guard_circuit_split hq hb hh P K0 sp y yl I Ii c cp Iz cz bas ort
        (fun j=>by rcases total j with e|e <;> subst j;exact P₀;exact P₁))
    · have z : w (X (A 1))=0 := by grind only
      obtain ⟨u,c0,act,ex,oj,oy,od⟩ := guard_exists (A 0) P₀ (A 1) z (fun t=>by
        have H:=mass t;simpa only [z,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] using H)
      exact Or.inr ⟨A 0,A 1,u,ab,mx _ P₀,c0,act,ex,oj,oy,od⟩
  · have z₀ : w (X (A 0))=0 := by grind only
    by_cases P₁ : 0<w (X (A 1))
    · obtain ⟨u,c0,act,ex,oj,oy,od⟩ := guard_exists (A 1) P₁ (A 0) z₀ (fun t=>by
        have H:=mass t;simpa only [z₀,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] using H)
      exact Or.inr ⟨A 1,A 0,u,Ne.symm ab,mx _ P₁,c0,act,ex,oj,oy,od⟩
    · have z₁ : w (X (A 1))=0 := by grind only
      have C : ∀ t,coordinates (fun k=>v (B.D k)) u t=0 := by
        intro t;simpa only [z₀,z₁,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] using mass t
      have all j : w j=0 := by
        refine Fin.addCases (motive:=fun j=>w j=0) ?_ ?_ j
        · intro j
          change w (X j)=0
          rcases total j with E|E
          · rw [E];exact z₀
          · rw [E];exact z₁
        · intro j
          refine Fin.addCases (motive:=fun j=>w (Fin.natAdd B.q j)=0) ?_ ?_ j
          · exact B.dd u C
          · exact zF
      have h := (W (I 0)).2 ⟨0,rfl⟩
      change 0<w (I 0) at h
      rw [all] at h
      grind only

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
