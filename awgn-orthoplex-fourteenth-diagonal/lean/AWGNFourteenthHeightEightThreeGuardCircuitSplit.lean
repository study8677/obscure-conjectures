import AWGNFourteenthHeightEightThreeGuardsBothActiveWeightRoute
import AWGNFourteenthHeightEightThreeGuardInitialRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.height_eight_three_guard_circuit_split {m n f h a : Nat}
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
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    (∀ j,0<extendRegularWeight I c (Fin.castAdd (B.b+f) j)) →
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  intro V g Iz cz bas ort active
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
  have ac := active (A 0)
  have bc := active (A 1)
  by_cases uc : ∃ k,0<u k
  · have bi {b' : Nat} (d : Fin b'→Fin B.b) (di : Function.Injective d) (dp : ∀ k,0<u (d k)) :
        CoordinateIndependent (Fin.cases (P.cov (A 1)).pk.val (fun k=>v (B.D (d k)))) := by
      let p : Fin (b'+1)→Fin (B.q+(B.b+f)) := Fin.cases (X (A 1)) (fun k=>D (d k))
      have eq : (fun k=>V (p k))=Fin.cases (P.cov (A 1)).pk.val (fun k=>v (B.D (d k))) := by
        funext k
        exact Fin.cases (motive:=fun k=>V (p k)=Fin.cases (P.cov (A 1)).pk.val (fun k=>v (B.D (d k))) k) (vx _) (fun k=>vd _) k
      rw [←eq]
      apply wb p
      · intro i j h
        have eh := congrArg (fun k : Fin (B.q+(B.b+f))=>k.val) h
        revert eh
        refine Fin.cases (motive:=fun i=>(p i).val=(p j).val→i=j) ?_ ?_ i
        · refine Fin.cases (motive:=fun j=>(p 0).val=(p j).val→0=j) (fun _=>rfl) ?_ j
          intro k e
          change (A 1).val=B.q+(d k).val at e
          have q := (A 1).isLt
          omega
        · intro k
          refine Fin.cases (motive:=fun j=>(p k.succ).val=(p j).val→k.succ=j) ?_ ?_ j
          · intro e
            change B.q+(d k).val=(A 1).val at e
            have q:=(A 1).isLt
            omega
          · intro l e
            change B.q+(d k).val=B.q+(d l).val at e
            exact congrArg Fin.succ (di (Fin.ext (by omega)))
      · exact fun k=>Fin.cases (motive:=fun k=>0<w (p k)) bc (fun k=>dp k) k
      · exact ac
      · intro k
        refine Fin.cases (motive:=fun k=>p k≠X (A 0)) ?_ ?_ k
        · intro h
          exact ab (Fin.ext (congrArg (fun k : Fin (B.q+(B.b+f))=>k.val) h.symm))
        · intro k h
          have e := congrArg (fun k : Fin (B.q+(B.b+f))=>k.val) h
          change B.q+(d k).val=(A 0).val at e
          have z:=(A 0).isLt
          omega
    exact (B.height_eight_three_guards_both_active_weight_route hq hb hh P K0 sp y yl _ _ ab (mx _ ac) (mx _ bc)
      _ _ ac bc u gr0 uc mass (fun d di dp=>bi d di dp)
      (fun k=>by simpa only [vx,vf] using wo (X (A 1)) (F k) bc (zF k))
      (fun k kp l=>by simpa only [vd,vf] using wo _ _ kp (zF l))
      (fun k kz=>by simpa only [vx,vd] using wo (X (A 1)) (D k) bc kz)
      (fun k j kp jz=>by simpa only [vd] using wo _ _ kp jz))
  · have uz : u=(fun _=>0) := funext (fun k=>by have E:=gr0 k;have N:=(fun h=>uc ⟨k,h⟩ : ¬0<u k);grind only)
    have rat := (dual_positive_quantities_nonzero _ _ bc ac).2.2.2
    have op p : (P.cov (A 0)).pk.val p+w (X (A 1))/w (X (A 0))*(P.cov (A 1)).pk.val p=0 := by
      have E := mass p
      rw [uz] at E
      simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at E
      have Z := awgn_normalize_quad (w (X (A 0))) (w (X (A 1))) 0 0
        ((P.cov (A 0)).pk.val p) ((P.cov (A 1)).pk.val p) 0 0 ac
        (by simpa only [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] using E)
      grind only
    have t := B.opposed_macros_any_guards_terminal hq (by omega) P _ _ ab (mx _ ac) (mx _ bc) _ rat op K0 sp y yl
    exact (by simpa only [show f+h-7=f+1 by omega] using t)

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
