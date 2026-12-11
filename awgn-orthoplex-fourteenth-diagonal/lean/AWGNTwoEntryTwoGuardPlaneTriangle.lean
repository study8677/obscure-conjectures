import AWGNFourPlaneCircuitRestrict
import AWGNIndexedSimplexWeights
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 22000000 in
theorem two_entry_two_guard_plane_triangle {n f : Nat}
    (M G : Fin 2→Fin n→R) (w : Fin 2→R) (y : Fin f→Fin n→R)
    (I : Fin 3→Fin (2+(2+f))) (Ii : Function.Injective I) (c : Fin 3→R) (cp : ∀ i,0<c i) :
    let V : Fin (2+(2+f))→Fin n→R := Fin.addCases M (Fin.addCases G y)
    let a : Fin (2+(2+f))→R := Fin.addCases w (Fin.addCases (fun _ : Fin 2=>(0:R)) (fun _ : Fin f=>1))
    (∀ i,a (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ i,CoordinateIndependent (fun j=>V (I (omitFamilyIndex i j)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    (∀ j,(∀ i,I i≠j)→0<a j ∧ V j=(fun _=>0)) →
    ∃ k : Fin 2,w k=0 ∧ (∀ j,j≠k→0<w j ∧ M j=(fun _=>0)) ∧ (∀ j,y j=(fun _=>0)) ∧
      ∃ u : Fin 2→R,(∀ d,0<u d) ∧ M k=(fun t=> -(coordinates G u t)) := by
  intro V a iz eq bas ext full
  obtain ⟨J,Ji,Jz,Jdep,Jbas,_Jext,_Jy,Jfull,Fz,allG⟩ :=
    four_active_plane_circuit_restrict rfl M w G y I Ii c iz eq bas ext (fun _=>full)
  let N : Fin 4→Fin n→R := Fin.addCases (motive:=fun _ : Fin (2+2)=>Fin n→R) M G
  let W : Fin 4→R := Fin.addCases (motive:=fun _ : Fin (2+2)=>R) w (fun _ : Fin 2=>(0:R))
  obtain ⟨d,de⟩ := allG rfl 0
  obtain ⟨e,ee⟩ := allG rfl 1
  have ne : d≠e := by
    intro h
    have g := de.symm.trans ((congrArg J h).trans ee)
    have v := congrArg (fun a : Fin 4=>a.val) g
    change 2=3 at v
    omega
  obtain ⟨p,pd,pe⟩ := (by decide : ∀ d e : Fin 3,∃ p,p≠d∧p≠e) d e
  have j2 : J p≠(2:Fin 4) := fun h=>pd (Ji (h.trans de.symm))
  have j3 : J p≠(3:Fin 4) := fun h=>pe (Ji (h.trans ee.symm))
  have rest : ∃ k : Fin 2,J p=Fin.castAdd 2 k := by
    rcases (by decide : ∀ t : Fin 4,t=0∨t=1∨t=2∨t=3) (J p) with h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact (j2 h).elim
    · exact (j3 h).elim
  obtain ⟨k,kp⟩ := rest
  have kz : w k=0 := by
    have z : W (J p)=0 := Jz p
    simpa only [kp,W,Fin.addCases_left] using z
  have all t : t=p∨t=d∨t=e :=
    (by decide : ∀ p d e : Fin 3,p≠d→p≠e→d≠e→∀ t,t=p∨t=d∨t=e) p d e pd pe ne t
  have outside (l : Fin 2) (lk : l≠k) : 0<w l ∧ M l=(fun _=>0) := by
    have out t : J t≠Fin.castAdd 2 l := by
      rcases all t with rfl|rfl|rfl
      · rw [kp]
        exact fun h=>lk (Fin.ext ((congrArg (fun t : Fin 4=>t.val) h).symm))
      · rw [de]
        have llt := l.isLt
        intro h
        have v := congrArg Fin.val h
        change 2=l.val at v
        omega
      · rw [ee]
        have llt := l.isLt
        intro h
        have v := congrArg Fin.val h
        change 3=l.val at v
        omega
    have z : 0<W (Fin.castAdd 2 l) ∧ N (Fin.castAdd 2 l)=(fun _=>0) := Jfull rfl _ out
    simpa only [W,N,Fin.addCases_left] using z
  let P : Fin 3→Fin 3 := Fin.cases p (Fin.cases d (fun _=>e))
  have Pi : Function.Injective P := by
    intro i j h
    rcases (by decide : ∀ t : Fin 3,t=0∨t=1∨t=2) i with rfl|rfl|rfl <;>
      rcases (by decide : ∀ t : Fin 3,t=0∨t=1∨t=2) j with rfl|rfl|rfl
    all_goals first | rfl | exact (pd h).elim | exact (pd h.symm).elim |
      exact (pe h).elim | exact (pe h.symm).elim | exact (ne h).elim | exact (ne h.symm).elim
  obtain ⟨v,vp,vz,_⟩ := positive_circuit_reindex (fun t=>N (J t)) c cp Jdep Jbas P Pi
  let u (d : Fin 2) := v d.succ/v 0
  have up d : 0<u d := (dual_positive_quantities_nonzero _ _ (vp d.succ) (vp 0)).2.2.2
  refine ⟨k,kz,outside,Fz rfl,u,up,?_⟩
  funext t
  have z := congrFun vz t
  change finSum (fun a=>v a*N (J (P a)) t)=0 at z
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
    AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at z
  change v 0*N (J p) t+(v 1*N (J d) t+v 2*N (J e) t)=0 at z
  rw [kp,de,ee] at z
  simp only [N,Fin.cast_refl,Fin.addCases_left] at z
  change v 0*M k t+(v 1*G 0 t+v 2*G 1 t)=0 at z
  have ne0 : v 0≠0 := by have p:=vp 0;grind only
  have m1 := AwgnFieldToolkit.div_mul_cancel (a:=v 1) ne0
  have m2 := AwgnFieldToolkit.div_mul_cancel (a:=v 2) ne0
  have mi := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) ne0
  have zs := congrArg (fun x:R=>x*(1/v 0)) z
  simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
    AwgnFieldToolkit.add_zero]
  change M k t= -(u 0*G 0 t+u 1*G 1 t)
  dsimp only [u]
  grind only

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
