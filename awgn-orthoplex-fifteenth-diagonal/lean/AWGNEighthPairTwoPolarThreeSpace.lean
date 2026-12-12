import AWGNEighthTwoMacroCompactDispatch
import AWGNDivergentTwoPolarCone

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent finSum coordinates codeGram)

theorem nonacute_two_polar_span_general {d : Nat}
    (p q x : Fin d→R) (pq : dot p q≤0)
    (det : 0<dot p p*dot q q-dot p q*dot p q)
    (px : dot p x≤0) (qx : dot q x≤0)
    (span : ∃ a b:R,∀ j,x j= -(a*p j+b*q j)) :
    ∃ a b:R,0≤a ∧ 0≤b ∧ ∀ j,x j= -(a*p j+b*q j) := by
  obtain ⟨a,b,eq⟩ := span
  have X : x=(fun j=>-(a*p j+b*q j)) := funext eq
  have Y : x=(fun j=>(-a)*p j+(-b)*q j) := by rw [X];funext j;grind only
  rw [Y,AwgnFieldProjection.dot_add_right,dot_scale_right_real,dot_scale_right_real] at px qx
  rw [dot_comm q p] at qx
  let P := dot p p
  let Q := dot q q
  let E := dot p q
  let D := P*Q-E*E
  change (-a)*P+(-b)*E≤0 at px
  change (-a)*E+(-b)*Q≤0 at qx
  have c0 : 0≤a*P+b*E := by grind only
  have c1 : 0≤a*E+b*Q := by grind only
  have pa := AwgnFieldToolkit.mul_nonneg (AwgnFieldProjection.dot_self_nonneg q) c0
  have pb := AwgnFieldToolkit.mul_nonneg (show 0≤ -E by exact (by dsimp [E];grind only)) c1
  have qa := AwgnFieldToolkit.mul_nonneg (AwgnFieldProjection.dot_self_nonneg p) c1
  have qb := AwgnFieldToolkit.mul_nonneg (show 0≤ -E by exact (by dsimp [E];grind only)) c0
  have aD : 0≤a*D := by dsimp [D];grind only
  have bD : 0≤b*D := by dsimp [D];grind only
  have pos (y : R) (L : 0≤y*D) : 0≤y := by
    by_cases h : 0≤y
    · exact h
    · have S := AwgnFieldToolkit.mul_pos (show 0< -y by grind only) (show 0<D from det)
      grind only
  exact ⟨a,b,pos _ aD,pos _ bD,eq⟩

theorem nonacute_three_polar_dependent_span {d : Nat}
    (p q x : Fin d→R) (pq : dot p q≤0)
    (det : 0<dot p p*dot q q-dot p q*dot p q)
    (px : dot p x≤0) (qx : dot q x≤0)
    (h : ¬CoordinateIndependent (Fin.cases x (Fin.cases p (fun _ : Fin 1=>q)))) :
    ∃ a b:R,0≤a ∧ 0≤b ∧ ∀ j,x j= -(a*p j+b*q j) := by
  classical
  apply nonacute_two_polar_span_general p q x pq det px qx
  unfold CoordinateIndependent at h
  simp only [Classical.not_forall] at h
  obtain ⟨c,hc,i,ci⟩ := h
  have eq j := hc j
  simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at eq
  have eq' j : c 0*x j+c 1*p j+c 2*q j=0 := by
    have H := eq j
    change c 0*x j+(c 1*p j+c 2*q j)=0 at H
    grind only
  have c0 : c 0≠0 := by
    intro c0
    have V : (fun j=>c 1*p j+c 2*q j)=(fun _=>0) := by
      funext j;have H:=eq' j;rw [c0,AwgnFieldToolkit.zero_mul] at H;grind only
    have H := congrArg (fun y=>dot p y) V
    have J := congrArg (fun y=>dot q y) V
    rw [AwgnFieldProjection.dot_add_right,dot_scale_right_real,dot_scale_right_real,
      AwgnFieldProjection.dot_zero_right] at H J
    rw [dot_comm q p] at J
    let D := dot p p*dot q q-dot p q*dot p q
    have dn : D≠0 := by have h : 0<D := det;grind only
    have inv := AwgnFieldToolkit.div_mul_cancel (a:=1) dn
    have eq1 : c 1*D=0 := by dsimp [D];grind only
    have eq2 : c 2*D=0 := by dsimp [D];grind only
    have h1 : c 1=0 := by have H:=congrArg (fun a:R=>a*(1/D)) eq1;grind only
    have h2 : c 2=0 := by have H:=congrArg (fun a:R=>a*(1/D)) eq2;grind only
    apply ci
    refine Fin.cases c0 (fun j=>Fin.cases h1 (fun j=>?_) j) i
    have E : j.succ.succ=(2:Fin 3) := Fin.ext (by have L:=j.isLt;change j.val+1+1=2;omega)
    rwa [E]
  refine ⟨c 1/c 0,c 2/c 0,fun j=>?_⟩
  have H := congrArg (fun a:R=>(1/c 0)*a) (eq' j)
  have N := AwgnFieldToolkit.div_mul_cancel (a:=1) c0
  have A := AwgnFieldToolkit.div_mul_cancel (a:=c 1) c0
  have B := AwgnFieldToolkit.div_mul_cancel (a:=c 2) c0
  grind only

theorem two_polar_three_space_bounded_selector {d k : Nat}
    (M : Nat→Fin (k+1)→Fin d→R) (b : Fin (k+1)→Fin 3→R)
    (W : Fin 2→Fin 3→R) (wi : CoordinateIndependent W)
    (wn : ∀ i j,i≠j→dot (W i) (W j)≤0) (pol : ∀ i j,dot (W i) (b j)≤0)
    (lim : ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (b i) (b j))) :
    HasTargetDotEdges k M := by
  obtain ⟨y,P⟩ := polar_projection_compress_dominance (p:=2) (d:=1) W wi wn b pol
  have A := target_dot_edges_of_compression M y (fun e=>dot (b e.1) (b e.2)) lim (fun i j _=>P i j)
  rwa [show k+1-1=k by omega] at A

theorem three_polar_three_space_independent_selector {d k : Nat}
    (M : Nat→Fin k→Fin d→R) (b : Fin k→Fin 3→R)
    (W : Fin 3→Fin 3→R) (wi : CoordinateIndependent W)
    (wn : ∀ i j,i≠j→dot (W i) (W j)≤0) (pol : ∀ i j,dot (W i) (b j)≤0)
    (lim : ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (b i) (b j))) :
    HasTargetDotEdges k M := by
  obtain ⟨y,P⟩ := polar_projection_compress_dominance (p:=3) (d:=0) W wi wn b pol
  have A := target_dot_edges_of_compression M y (fun e=>dot (b e.1) (b e.2)) lim (fun i j _=>P i j)
  rwa [Nat.sub_zero] at A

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
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
