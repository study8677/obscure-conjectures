import AWGNManyAtomPartialPhysicalCancel
import AWGNMovingIndependentProbeCancel

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

private theorem family_linear_calibration_add {a h d : Nat} (A : Fin a→Fin d→R) (α : Fin a→R)
    (D : Fin h→Fin a→R) (c : Fin h→R) (k : R) (kp : 0<k) (j : Fin d) :
    k*coordinates A (fun i=>α i+finSum (fun u=>c u*D u i)/k) j=
      k*coordinates A α j+coordinates (fun u=>coordinates A (D u)) c j := by
  have nz : k≠0 := by grind only
  have F i : k*(α i+finSum (fun u=>c u*D u i)/k)*A i j=
      (k*α i)*A i j+finSum (fun u=>c u*(D u i*A i j)) := by
    have Z := div_mul_cancel (a:=finSum (fun u=>c u*D u i)) nz
    rw [show (fun u=>c u*(D u i*A i j))=(fun u=>A i j*(c u*D u i)) by funext u;grind only,
      AwgnFieldProjection.finSum_scale]
    grind only
  unfold coordinates
  rw [←AwgnFieldProjection.finSum_scale,←AwgnFieldProjection.finSum_scale]
  have H : (fun i=>k*((α i+finSum (fun u=>c u*D u i)/k)*A i j))=
      (fun i=>(k*α i)*A i j+finSum (fun u=>c u*(D u i*A i j))) := by
    funext i
    have G := F i
    grind only
  rw [H,AwgnFieldProjection.finSum_add,AwgnFieldProjection.finSum_swap]
  congr 1
  · exact congrArg finSum (funext (fun i=>by grind only))
  · exact congrArg finSum (funext (fun i=>by rw [AwgnFieldProjection.finSum_scale]))

set_option maxHeartbeats 27000000 in
theorem moving_double_history_guard_family_retune {a b h k d zc : Nat}
    (E : Fin h→Fin d→R) (F : Fin k→Fin d→R) (y : Fin d→R) (e : Fin zc→Fin d→R)
    (EI : CoordinateIndependent (joinVectors (Fin.cases y (joinVectors E F)) e))
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin b→Fin d→R)
    (G : Nat→Fin zc→Fin d→R) (vg : Nat→Fin zc→R) (vgp : ∀ t j,0<vg t j)
    (α : Nat→Fin a→R) (β : Nat→Fin b→R) (D : Nat→Fin h→Fin a→R) (L : Nat→Fin k→Fin b→R)
    (w u g v : Nat→R) (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (gp : ∀ t,0<g t) (vp : ∀ t,0<v t)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i)
    (ag : RealConverges (fun t=>g t/w t) 0) (bg : RealConverges (fun t=>v t/u t) 0)
    (ar : ∀ i j,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (D t i j/(g t*α t j))≤M)
    (br : ∀ i j,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (L t i j/(v t*β t j))≤M)
    (AL : ∀ i j,RealConverges (fun t=>coordinates (A t) (D t i) j) (E i j))
    (BL : ∀ i j,RealConverges (fun t=>coordinates (B t) (L t i) j) (F i j))
    (c : R) (e' : Fin zc→R) (cp : 0<c) (ep : ∀ k,0<e' k)
    (eL : ∀ k j,RealConverges (fun t=>vg t k*G t k j) (e k j))
    (xL : ∀ j,RealConverges (fun t=>w t*coordinates (A t) (α t) j) (-(c*y j+coordinates e e' j)))
    (yL : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (y j)) :
    ∃ J : Nat,∃ θ : Nat→Fin a→R,∃ γ : Nat→Fin b→R,∃ μ : Nat→R,∃ ν : Nat→Fin zc→R,
      (∀ t i,0<θ t i ∧ α (t+J) i≤2*θ t i ∧ θ t i≤2*α (t+J) i) ∧
      (∀ t,0<μ t) ∧ RealConverges (fun t=>w (t+J)*μ t/u (t+J)) c ∧
      (∀ t i,0<γ t i ∧ μ t*β (t+J) i≤2*γ t i ∧ γ t i≤2*(μ t*β (t+J) i)) ∧
      (∀ t k,0<ν t k) ∧ (∀ k,RealConverges (fun t=>w (t+J)*ν t k/vg (t+J) k) (e' k)) ∧
      let X := fun t j=>coordinates (A (t+J)) (θ t) j+coordinates (B (t+J)) (γ t) j+coordinates (G (t+J)) (ν t) j
      (∀ t i,dot (joinVectors (Fin.cases y (joinVectors E F)) e i) (X t)=0) ∧
      ∀ j,RealConverges (fun t=>w (t+J)*X t j) 0 := by
  let V0 : Fin ((h+k)+1)→Fin d→R := Fin.cases y (joinVectors E F)
  let P := fun t j=>w t*coordinates (A t) (α t) j
  let C0 : Nat→Fin ((h+k)+1)→Fin d→R := fun t=>Fin.cases (fun j=>u t*coordinates (B t) (β t) j)
    (joinVectors (fun i=>coordinates (A t) (D t i)) (fun i=>coordinates (B t) (L t i)))
  let V := joinVectors V0 e
  let C := fun t=>joinVectors (C0 t) (fun k j=>vg t k*G t k j)
  let base : Fin (((h+k)+1)+zc)→R := Fin.addCases (Fin.cases c (fun _=>0)) e'
  have CL0 i j : RealConverges (fun t=>C0 t i j) (V0 i j) := by
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>C0 t i j) (V0 i j)) (yL j) ?_ i
    intro i
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>C0 t i.succ j) (V0 i.succ j)) ?_ ?_ i
    · intro i;simpa only [C0,V0,Fin.cases_succ,joinVectors,Fin.addCases_left] using AL i j
    · intro i;simpa only [C0,V0,Fin.cases_succ,joinVectors,Fin.addCases_right] using BL i j
  have CL i j : RealConverges (fun t=>C t i j) (V i j) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>C t i j) (V i j))
      (fun i=>by simpa only [C,V,joinVectors,Fin.addCases_left] using CL0 i j)
      (fun k=>by simpa only [C,V,joinVectors,Fin.addCases_right] using eL k j) i
  have baseEq : coordinates V base=(fun j=> -(-(c*y j+coordinates e e' j))) := by
    funext j
    rw [show V=joinVectors V0 e from rfl,AwgnFieldProjection.join_coordinates]
    have right : (fun u=>base (Fin.natAdd ((h+k)+1) u))=e' := by funext j;exact Fin.addCases_right j
    rw [right]
    have left : coordinates V0 (fun i=>base (Fin.castAdd zc i)) j=c*y j := by
      unfold coordinates
      rw [AwgnFieldProjection.finSum_succ]
      simp only [V0,base,Fin.addCases_left,Fin.cases_zero,Fin.cases_succ,AwgnFieldToolkit.zero_mul,
        AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
    rw [left]
    grind only
  obtain ⟨J,z,zL,zO,zR⟩ := moving_independent_probe_cancel C V P (fun j=> -(c*y j+coordinates e e' j)) base EI CL xL baseEq
  let p t := z t (Fin.castAdd zc (0:Fin ((h+k)+1)))
  let da t i := z t (Fin.castAdd zc (Fin.castAdd k i).succ)
  let db t i := z t (Fin.castAdd zc (Fin.natAdd h i).succ)
  let de t j := z t (Fin.natAdd ((h+k)+1) j)
  let dc t i := db t i/p t
  have pL : RealConverges p c := zL (Fin.castAdd zc (0:Fin ((h+k)+1)))
  have daL i : RealConverges (fun t=>da t i) 0 := by simpa only [base,da,Fin.addCases_left,Fin.cases_succ] using zL (Fin.castAdd zc (Fin.castAdd k i).succ)
  have dbL i : RealConverges (fun t=>db t i) 0 := by simpa only [base,db,Fin.addCases_left,Fin.cases_succ] using zL (Fin.castAdd zc (Fin.natAdd h i).succ)
  have dcL i : RealConverges (fun t=>dc t i) 0 := by
    have X := limit_mul _ _ _ _ (dbL i) (convergent_inverse_of_positive_limit _ _ cp pL)
    have T t : dc t i=db t i*(1/p t) := by dsimp [dc];grind only
    simpa only [T,AwgnFieldToolkit.zero_mul] using X
  have AB := many_atom_signed_room_refine D g w α gp wp ap ag ar
  have BB := many_atom_signed_room_refine L v u β vp up bp bg br
  obtain ⟨_,Ja,ha⟩ := many_atom_correction_positive (fun t=>w (t+J)) (fun t=>α (t+J))
    (fun t=>D (t+J)) da (fun _=>wp _) (fun _=>ap _) daL (fun i j=>by
      obtain ⟨N,H⟩ := (AB i j).2
      exact ⟨2,by grind only,N,fun t ht=>H (t+J) (by omega)⟩)
  obtain ⟨_,Jb,hb⟩ := many_atom_correction_positive (fun t=>u (t+J)) (fun t=>β (t+J))
    (fun t=>L (t+J)) dc (fun _=>up _) (fun _=>bp _) dcL (fun i j=>by
      obtain ⟨N,H⟩ := (BB i j).2
      exact ⟨2,by grind only,N,fun t ht=>H (t+J) (by omega)⟩)
  have deL j : RealConverges (fun t=>de t j) (e' j) := by simpa only [base,de,Fin.addCases_right] using zL (Fin.natAdd ((h+k)+1) j)
  obtain ⟨Je,he⟩ := general_finite_common_tail (fun t j=>0<de t j) (fun j=>limit_strict_positive_eventually (deL j) (ep j))
  obtain ⟨Jp,hp⟩ := limit_strict_positive_eventually pL cp
  let N := Ja+Jb+Jp+Je
  let η t := t+N
  let τ t := η t+J
  let θ t i := α (τ t) i+finSum (fun j=>da (η t) j*D (τ t) j i)/w (τ t)
  let γ0 t i := β (τ t) i+finSum (fun j=>dc (η t) j*L (τ t) j i)/u (τ t)
  let μ t := p (η t)*u (τ t)/w (τ t)
  let γ t i := μ t*γ0 t i
  have ts t : t+(N+J)=τ t := by dsimp [η,τ];omega
  have pp t : 0<p (η t) := hp _ (by dsimp [η,N];omega)
  have μp t : 0<μ t := (dual_positive_quantities_nonzero _ _ (mul_pos (pp t) (up _)) (wp _)).2.2.2
  have ha' t i : 0<θ t i ∧ α (τ t) i≤2*θ t i ∧ θ t i≤2*α (τ t) i := by
    have eq : t+(Jb+Jp+Je)+Ja=η t := by dsimp [η,N];omega
    simpa only [eq,θ,τ] using ha (t+(Jb+Jp+Je)) i
  have hb' t i : 0<γ0 t i ∧ β (τ t) i≤2*γ0 t i ∧ γ0 t i≤2*β (τ t) i := by
    have eq : t+(Ja+Jp+Je)+Jb=η t := by dsimp [η,N];omega
    simpa only [eq,γ0,τ] using hb (t+(Ja+Jp+Je)) i
  have μe t : w (τ t)*μ t=p (η t)*u (τ t) := by
    have H := div_mul_cancel (a:=p (η t)*u (τ t)) (show w (τ t)≠0 by have w:=wp (τ t);grind only)
    dsimp only [μ]
    grind only
  have μr t : w (τ t)*μ t/u (τ t)=p (η t) := by
    rw [μe]
    have H := div_mul_cancel (a:=p (η t)*u (τ t)) (show u (τ t)≠0 by have p:=up (τ t);grind only)
    have C := div_mul_cancel (a:=(1:R)) (show u (τ t)≠0 by have p:=up (τ t);grind only)
    have R := congrArg (fun z:R=>z*(1/u (τ t))) H
    grind only
  let ν t k := de (η t) k*vg (τ t) k/w (τ t)
  have np t k : 0<ν t k := (dual_positive_quantities_nonzero _ _
    (mul_pos (he (η t) (by dsimp [η,N];omega) k) (vgp _ k)) (wp _)).2.2.2
  have νe t k : w (τ t)*ν t k=de (η t) k*vg (τ t) k := by
    have H := div_mul_cancel (a:=de (η t) k*vg (τ t) k) (show w (τ t)≠0 by have w:=wp (τ t);grind only)
    dsimp only [ν]
    grind only
  have νr t k : w (τ t)*ν t k/vg (τ t) k=de (η t) k := by
    rw [νe]
    have H := div_mul_cancel (a:=de (η t) k*vg (τ t) k) (show vg (τ t) k≠0 by have p:=vgp (τ t) k;grind only)
    have C := div_mul_cancel (a:=(1:R)) (show vg (τ t) k≠0 by have p:=vgp (τ t) k;grind only)
    have R := congrArg (fun z:R=>z*(1/vg (τ t) k)) H
    grind only
  let X := fun t j=>coordinates (A (τ t)) (θ t) j+coordinates (B (τ t)) (γ t) j+coordinates (G (τ t)) (ν t) j
  have EQ t j : w (τ t)*X t j=P (τ t) j+coordinates (C (τ t)) (z (η t)) j := by
    have aEq := family_linear_calibration_add (A (τ t)) (α (τ t)) (D (τ t)) (da (η t)) (w (τ t)) (wp _) j
    have bEq := family_linear_calibration_add (B (τ t)) (β (τ t)) (L (τ t)) (dc (η t)) (u (τ t)) (up _) j
    change w (τ t)*coordinates (A (τ t)) (θ t) j=_ at aEq
    change u (τ t)*coordinates (B (τ t)) (γ0 t) j=_ at bEq
    have Bc : p (η t)*coordinates (fun i=>coordinates (B (τ t)) (L (τ t) i)) (dc (η t)) j=
        coordinates (fun i=>coordinates (B (τ t)) (L (τ t) i)) (db (η t)) j := by
      unfold coordinates
      rw [←AwgnFieldProjection.finSum_scale]
      congr 1
      funext i
      have H := div_mul_cancel (a:=db (η t) i) (show p (η t)≠0 by have p:=pp t;grind only)
      dsimp [dc]
      grind only
    have Ce : coordinates (C (τ t)) (z (η t)) j=p (η t)*(u (τ t)*coordinates (B (τ t)) (β (τ t)) j)+
        (coordinates (fun i=>coordinates (A (τ t)) (D (τ t) i)) (da (η t)) j+
        coordinates (fun i=>coordinates (B (τ t)) (L (τ t) i)) (db (η t)) j)+coordinates (fun k j=>vg (τ t) k*G (τ t) k j) (de (η t)) j := by
      rw [show C (τ t)=joinVectors (C0 (τ t)) (fun k j=>vg (τ t) k*G (τ t) k j) from rfl,
        AwgnFieldProjection.join_coordinates]
      unfold coordinates
      rw [AwgnFieldProjection.finSum_succ (n:=h+k),AwgnFieldProjection.finSum_partition (m:=h) (k:=k)]
      simp only [C0,p,da,db,de,Fin.cases_zero,Fin.cases_succ,joinVectors,Fin.addCases_left,Fin.addCases_right,
        coordinates]
    unfold X γ
    rw [AwgnFieldProjection.coordinates_scale,Ce]
    dsimp only [P]
    have E := congrArg (fun z:R=>p (η t)*z) bEq
    have B := μe t
    have Q : w (τ t)*coordinates (G (τ t)) (ν t) j=
        coordinates (fun k j=>vg (τ t) k*G (τ t) k j) (de (η t)) j := by
      unfold coordinates
      rw [←AwgnFieldProjection.finSum_scale]
      congr 1
      funext i
      have L := νe t i
      grind only
    grind only
  have vO t i : dot (V i) (X t)=0 := by
    have H := zO (η t) i
    have Eq : (fun j=>w (τ t)*X t j)=(fun j=>P (τ t) j+coordinates (C (τ t)) (z (η t)) j) := funext (EQ t)
    change dot (V i) (fun j=>P (τ t) j+coordinates (C (τ t)) (z (η t)) j)=0 at H
    rw [←Eq,dot_scale_right_real] at H
    have C := div_mul_cancel (a:=(1:R)) (show w (τ t)≠0 by have p:=wp (τ t);grind only)
    have Z := congrArg (fun z:R=>z*(1/w (τ t))) H
    grind only
  refine ⟨N+J,θ,γ,μ,ν,?_,μp,?_,?_,np,?_,?_⟩
  · intro t i;simpa only [ts] using ha' t i
  · simpa only [ts,μr] using convergence_after_common_tail _ _ pL N
  · intro t i
    rw [ts]
    obtain ⟨p,l,h⟩ := hb' t i
    have l' := AwgnFieldToolkit.mul_le_mul_of_nonneg_left l (le_of_lt (μp t))
    have h' := AwgnFieldToolkit.mul_le_mul_of_nonneg_left h (le_of_lt (μp t))
    unfold γ
    exact ⟨mul_pos (μp t) p,by grind only,by grind only⟩
  · intro k;simpa only [ts,νr] using convergence_after_common_tail _ _ (deL k) N
  · constructor
    · intro t i;simpa only [ts] using vO t i
    · intro j
      simp only [ts]
      change RealConverges (fun t=>w (τ t)*X t j) 0
      simp only [EQ]
      exact convergence_after_common_tail _ _ (zR j) N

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
