import AWGNFiveThreeSpaceCircuitRestrict
import AWGNContainedFullCircuitReindex
import AWGNIndexedSimplexWeights
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 22000000 in
theorem two_entry_three_guard_space_tetrahedron {n f b : Nat} (hb : b=3)
    (M : Fin 2→Fin n→R) (G : Fin b→Fin n→R) (w : Fin 2→R) (y : Fin f→Fin n→R)
    (I : Fin 4→Fin (2+(b+f))) (Ii : Function.Injective I) (c : Fin 4→R) (cp : ∀ i,0<c i) :
    let V : Fin (2+(b+f))→Fin n→R := Fin.addCases M (Fin.addCases G y)
    let a : Fin (2+(b+f))→R := Fin.addCases w (Fin.addCases (fun _ : Fin b=>(0:R)) (fun _ : Fin f=>1))
    (∀ i,a (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ i,CoordinateIndependent (fun j=>V (I (omitFamilyIndex i j)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    (∀ j,(∀ i,I i≠j)→0<a j ∧ V j=(fun _=>0)) →
    ∃ k : Fin 2,w k=0 ∧ (∀ j,j≠k→0<w j ∧ M j=(fun _=>0)) ∧ (∀ j,y j=(fun _=>0)) ∧
      ∃ u : Fin b→R,(∀ d,0<u d) ∧ M k=(fun t=> -(coordinates G u t)) := by
  subst b
  intro V a iz eq bas ext full
  obtain ⟨J,Ji,Jz,Jdep,Jbas,_Jext,_Jy,Jfull,Fz,allG⟩ :=
    five_active_three_space_circuit_restrict rfl M w G y I Ii c iz eq bas ext (fun _=>full)
  let N : Fin 5→Fin n→R := Fin.addCases (motive:=fun _ : Fin (2+3)=>Fin n→R) M G
  let W : Fin 5→R := Fin.addCases (motive:=fun _ : Fin (2+3)=>R) w (fun _ : Fin 3=>0)
  obtain ⟨a,ae⟩ := allG rfl 0
  obtain ⟨b,be⟩ := allG rfl 1
  obtain ⟨c',ce⟩ := allG rfl 2
  have ab : a≠b := by
    intro h
    have v := congrArg (fun a : Fin 5=>a.val) (ae.symm.trans ((congrArg J h).trans be))
    change 2=3 at v
    omega
  have ac : a≠c' := by
    intro h
    have v := congrArg (fun a : Fin 5=>a.val) (ae.symm.trans ((congrArg J h).trans ce))
    change 2=4 at v
    omega
  have bc : b≠c' := by
    intro h
    have v := congrArg (fun a : Fin 5=>a.val) (be.symm.trans ((congrArg J h).trans ce))
    change 3=4 at v
    omega
  have rem : ∀ a b c : Fin 4,a≠b→a≠c→b≠c→∃ p,p≠a∧p≠b∧p≠c∧∀ t,t=p∨t=a∨t=b∨t=c := by decide
  obtain ⟨p,pa,pb,pc,all⟩ := rem a b c' ab ac bc
  have n2 : J p≠(2:Fin 5) := fun h=>pa (Ji (h.trans ae.symm))
  have n3 : J p≠(3:Fin 5) := fun h=>pb (Ji (h.trans be.symm))
  have n4 : J p≠(4:Fin 5) := fun h=>pc (Ji (h.trans ce.symm))
  have rest : ∃ k : Fin 2,J p=Fin.castAdd 3 k := by
    rcases (by decide : ∀ t : Fin 5,t=0∨t=1∨t=2∨t=3∨t=4) (J p) with h|h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact (n2 h).elim
    · exact (n3 h).elim
    · exact (n4 h).elim
  obtain ⟨k,kp⟩ := rest
  have kz : w k=0 := by
    have z : W (J p)=0 := Jz p
    simpa only [kp,W,Fin.addCases_left] using z
  have outside (l : Fin 2) (lk : l≠k) : 0<w l ∧ M l=(fun _=>0) := by
    have out t : J t≠Fin.castAdd 3 l := by
      rcases all t with rfl|rfl|rfl|rfl
      · rw [kp]
        exact fun h=>lk (Fin.ext ((congrArg (fun t : Fin 5=>t.val) h).symm))
      · intro h
        have llt := l.isLt
        have v := congrArg (fun t : Fin 5=>t.val) (ae.symm.trans h)
        change 2=l.val at v
        omega
      · intro h
        have llt := l.isLt
        have v := congrArg (fun t : Fin 5=>t.val) (be.symm.trans h)
        change 3=l.val at v
        omega
      · intro h
        have llt := l.isLt
        have v := congrArg (fun t : Fin 5=>t.val) (ce.symm.trans h)
        change 4=l.val at v
        omega
    have z : 0<W (Fin.castAdd 3 l) ∧ N (Fin.castAdd 3 l)=(fun _=>0) := Jfull rfl _ out
    simpa only [W,N,Fin.addCases_left] using z
  let T : Fin 4→Fin 5 := Fin.cases (Fin.castAdd 3 k) (Fin.natAdd 2)
  have inc t : ∃ j,T j=J t := by
    rcases all t with rfl|rfl|rfl|rfl
    · exact ⟨0,kp.symm⟩
    · exact ⟨1,ae.symm⟩
    · exact ⟨2,be.symm⟩
    · exact ⟨3,ce.symm⟩
  obtain ⟨_,v,vp,vz,_⟩ := contained_full_circuit_reindex N J T Ji inc c cp Jdep Jbas
  let u (d : Fin 3) := v d.succ/v 0
  have up d : 0<u d := (dual_positive_quantities_nonzero _ _ (vp d.succ) (vp 0)).2.2.2
  refine ⟨k,kz,outside,Fz rfl,u,up,?_⟩
  funext t
  have z := congrFun vz t
  change finSum (fun a=>v a*N (T a) t)=0 at z
  rw [AwgnFieldProjection.finSum_succ] at z
  change v 0*N (T 0) t+finSum (fun a : Fin 3=>v a.succ*N (T a.succ) t)=0 at z
  have t0 : N (T 0)=M k := by simp only [N,T,Fin.cases_zero,Fin.addCases_left]
  have ts a : N (T a.succ)=G a := by simp only [N,T,Fin.cases_succ,Fin.addCases_right]
  simp only [t0,ts] at z
  have nz : v 0≠0 := by have p:=vp 0;grind only
  have scale : u=(fun d=>(1/v 0)*v d.succ) := funext (fun d=>by dsimp [u];grind only)
  rw [scale,AwgnFieldProjection.coordinates_scale]
  have q := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) nz
  have l := congrArg (fun x:R=>x*(1/v 0)) z
  change M k t= -((1/v 0)*finSum (fun a : Fin 3=>v a.succ*G a t))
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
