import AWGNTwoPolarActiveLabels
import AWGNFullTailRankTwoGuardRoutesSix

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum)

theorem two_guard_coordinates_singleton {d : Nat} (D : Fin 2→Fin d→R) (c : Fin 2→R)
    (u w : Fin 2) (uw : u≠w) (wz : c w=0) :
    coordinates D c=(fun j=>c u*D u j) := by
  have all i : i=u ∨ i=w := by
    rcases two_polar_label_covers u i with h|h
    · exact Or.inl h
    · have t : other_polar_label u=w := by
        rcases two_polar_label_covers u w with h|h
        · exact (uw h.symm).elim
        · exact h.symm
      exact Or.inr (h.trans t)
  funext j
  unfold coordinates
  have E : (fun i=>c i*D i j)=(fun i=>if i=u then c u*D u j else 0) := by
    funext i
    rcases all i with rfl|rfl
    · rw [ite_eq_left rfl]
    · rw [ite_eq_right (Ne.symm uw),wz,AwgnFieldToolkit.zero_mul]
  rw [E,AwgnFieldProjection.finSum_single]

set_option maxHeartbeats 12000000 in
theorem two_guard_proper_first_packet {d n : Nat}
    (D : Fin 2→Fin d→R) (x : Fin n→Fin d→R) (g : Fin n→R)
    (b : Fin n→Fin 2→R) (b0 : ∀ i a,0≤b i a)
    (repr : ∀ i,x i=(fun j=> -(coordinates D (b i) j)))
    (sep : ∀ i a a',b i a=0→0<b i a'→dot (D a) (D a')=0)
    (act : ∀ i,g i=0→∃ a,0<b i a)
    (path : (∃ r,g r=0 ∧ (∃ a,b r a=0) ∧ (∀ j,j≠r→0<g j) ∧
        (∀ j,j≠r→∀ a,0<b r a→dot (D a) (x j)=0)) ∨
      ∃ r r',r≠r' ∧ g r=0 ∧ g r'=0 ∧ dot (D 0) (D 1)=0 ∧
        (∀ a,0<b r a→b r' a=0) ∧ (∀ i,i≠r→i≠r'→0<g i ∧ x i=(fun _=>0))) :
    ∃ (r : Fin n) (u w : Fin 2),u≠w ∧ g r=0 ∧ 0<b r u ∧
      x r=(fun j=> -(b r u*D u j)) ∧ dot (D u) (D w)=0 ∧ ∀ j,j≠r→dot (D u) (x j)=0 := by
  classical
  rcases path with ⟨r,rz,⟨w,wz⟩,_,ort⟩|⟨r,s,rs,rz,sz,_,dis,other⟩
  · obtain ⟨u,up⟩ := act r rz
    have uw : u≠w := by intro e;subst w;rw [wz] at up;grind only
    refine ⟨r,u,w,uw,rz,up,?_,?_,fun j ne=>ort j ne u up⟩
    · rw [repr r,two_guard_coordinates_singleton D (b r) u w uw wz]
    · rw [dot_comm];exact sep r w u wz up
  · obtain ⟨u,up⟩ := act r rz
    obtain ⟨w,wp⟩ := act s sz
    have bsu := dis u up
    have uw : u≠w := by intro e;subst w;rw [bsu] at wp;grind only
    have brw : b r w=0 := by
      apply Classical.byContradiction
      intro no
      have p : 0<b r w := by have h:=b0 r w;grind only
      have o := dis w p
      rw [o] at wp
      grind only
    have ort : dot (D u) (D w)=0 := by rw [dot_comm];exact sep r w u brw up
    refine ⟨r,u,w,uw,rz,up,?_,ort,?_⟩
    · rw [repr r,two_guard_coordinates_singleton D (b r) u w uw brw]
    · intro j ne
      by_cases je : j=s
      · subst j
        rw [repr s,two_guard_coordinates_singleton D (b s) w u (Ne.symm uw) bsu,
          show (fun j=> -(b s w*D w j))=(fun j=>(-b s w)*D w j) by funext j;grind only,
          dot_scale_right_real,ort,AwgnFieldToolkit.mul_zero]
      · rw [(other j ne je).2,AwgnFieldProjection.dot_zero_right]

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
