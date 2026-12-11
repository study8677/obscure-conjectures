import AWGNOneSidedMacroLine
import AWGNHeavySpanningPolarZero

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_sub CoordinateIndependent)
open AwgnFieldToolkit (div_mul_cancel)

theorem three_reference_line_representation {n : Nat}
    (W : Fin n→Fin (n+3)→R) (E : Fin 3→Fin (n+3)→R) (p : Fin (n+3)→R)
    (Wo : ∀ i,dot (W i) (W i)=1) (Woff : ∀ i j,i≠j→dot (W i) (W j)=0)
    (ei : CoordinateIndependent E) (en : ∀ i j,dot (W j) (E i)=0)
    (orth : ∀ i,i≠0→dot (E i) (E 0)=0) (ep : 0<dot (E 0) (E 0))
    (pn : ∀ j,dot (W j) p=0) (pe : ∀ i,i≠0→dot (E i) p=0) :
    ∀ j,p j=(dot (E 0) p/dot (E 0) (E 0))*E 0 j := by
  let c := dot (E 0) p/dot (E 0) (E 0)
  let q := fun j=>p j-c*E 0 j
  have qn j : dot (W j) q=0 := by
    unfold q
    rw [dot_sub,dot_scale_right_real,pn,en,AwgnFieldToolkit.mul_zero]
    grind only
  have qe i : dot (E i) q=0 := by
    unfold q
    rw [dot_sub,dot_scale_right_real]
    by_cases z : i=0
    · subst i
      have h : c*dot (E 0) (E 0)=dot (E 0) p :=
        div_mul_cancel (by grind only)
      rw [h]
      grind only
    · rw [pe i z,orth i z,AwgnFieldToolkit.mul_zero]
      grind only
  have h := codim_three_normal_basis_polar_zero W E q Wo Woff ei en qn qe
  intro j
  have r := congrFun h j
  change p j-c*E 0 j=0 at r
  change p j=c*E 0 j
  grind only

set_option maxHeartbeats 1700000 in
theorem singleton_three_reference_macro_routes {n : Nat} {g : Type}
    (W : Fin n→Fin (n+3)→R) (E : Fin 3→Fin (n+3)→R)
    (Wo : ∀ i,dot (W i) (W i)=1) (Woff : ∀ i j,i≠j→dot (W i) (W j)=0)
    (ei : CoordinateIndependent E) (en : ∀ i j,dot (W j) (E i)=0)
    (orth : ∀ i,i≠0→dot (E i) (E 0)=0) (ep : 0<dot (E 0) (E 0))
    (U P : Nat→g→Fin (n+3)→R) (Y : Nat→Fin (n+3)→R)
    (s : Nat→R) (w : Nat→g→R) (L : g→R) (p : g→Fin (n+3)→R) (K : R)
    (s0 : ∀ t,0≤s t) (sL : RealConverges s 0)
    (yL : ∀ j,RealConverges (fun t=>s t*Y t j) (E 0 j))
    (w0 : ∀ t i,0≤w t i) (L0 : ∀ i,0≤L i)
    (wL : ∀ i,RealConverges (fun t=>w t i) (L i))
    (pL : ∀ i j,RealConverges (fun t=>w t i*P t i j) (p i j))
    (mass : ∀ i,L i+coordSize (p i)=1)
    (pn : ∀ i j,dot (W j) (p i)=0) (pe : ∀ i j,j≠0→dot (E j) (p i)=0)
    (pair : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (U t i) (U t j)) (fun t=>dot (P t i) (P t j)) K)
    (single : ∀ i,RelativeScoreTail (fun t=>dot (U t i) (Y t)) (fun t=>dot (P t i) (Y t)) K) :
    (∀ i j,i≠j→∃ h,0≤h ∧ RealConverges (fun t=>dot (U t i) (U t j)) h) ∨
    ∃ i,L i=0 ∧ ∃ c:R,c<0 ∧ (∀ j,p i j=c*E 0 j) ∧
      ∀ j,j≠i→L j=1 ∧ p j=(fun _=>0) ∧ ∀ a,RealConverges (fun t=>P t j a) 0 := by
  let c i := dot (E 0) (p i)/dot (E 0) (E 0)
  have rep i : p i=(fun j=>c i*E 0 j) := funext
    (three_reference_line_representation W E (p i) Wo Woff ei en orth ep (pn i) (pe i))
  have Z : coordSize (fun _ : Fin (n+3)=>(0:R))=0 := by
    simp only [coordSize,show realAbs (0:R)=0 by unfold realAbs;split <;> grind only,AwgnFieldProjection.finSum_zero]
  have zp i (h : c i=0) : p i=(fun _=>0) := by rw [rep,h];funext j;rw [AwgnFieldToolkit.zero_mul]
  have nz i (h : L i=0) : c i≠0 := by
    intro e
    have H := mass i
    rw [h,zp i e,Z] at H
    grind only
  rcases singleton_one_sided_macro_line_routes U P Y s w L c (E 0) K ep s0 sL yL w0 L0 wL
    (fun i j=>by rw [←congrFun (rep i) j];exact pL i j) nz pair single with h|⟨i,i0,h,rest⟩
  · exact Or.inl h
  · right
    refine ⟨i,i0,c i,h,congrFun (rep i),fun j ne=>?_⟩
    obtain ⟨_,e,lim⟩ := rest j ne
    have p0 := zp j e
    have m := mass j
    rw [p0,Z,AwgnFieldToolkit.add_zero] at m
    exact ⟨m,p0,lim⟩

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
