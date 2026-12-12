import AWGNFiveThreeSpaceCircuitRestrict
import AWGNContainedFullCircuitReindex
import AWGNIndexedSimplexWeights
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem three_entry_two_guard_space_tetrahedron {n f : Nat}
    (M : Fin 3→Fin n→R) (G : Fin 2→Fin n→R) (w : Fin 3→R) (y : Fin f→Fin n→R)
    (I : Fin 4→Fin (3+(2+f))) (Ii : Function.Injective I) (c : Fin 4→R) (cp : ∀ i,0<c i) :
    let V : Fin (3+(2+f))→Fin n→R := Fin.addCases M (Fin.addCases G y)
    let a : Fin (3+(2+f))→R := Fin.addCases w (Fin.addCases (fun _ : Fin 2=>(0:R)) (fun _ : Fin f=>1))
    (∀ i,a (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ i,CoordinateIndependent (fun j=>V (I (omitFamilyIndex i j)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    (∀ j,(∀ i,I i≠j)→0<a j ∧ V j=(fun _=>0)) →
    ∃ i j k : Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ i.val<j.val ∧ w i=0 ∧ w j=0 ∧
      0<w k ∧ M k=(fun _=>0) ∧ (∀ j,y j=(fun _=>0)) ∧
      ∃ r : R,0<r ∧ ∃ u : Fin 2→R,(∀ a,0<u a) ∧
      (∀ t,M i t+r*M j t+coordinates G u t=0) ∧
      CoordinateIndependent (Fin.cases (M j) G) := by
  intro V a iz eq bas ext full
  obtain ⟨J,Ji,zJ,dep,ind,_ort,_fy,Jfull,yz,allG⟩ :=
    five_active_three_space_circuit_restrict rfl M w G y I Ii c iz eq bas ext (fun _=>full)
  let N : Fin 5→Fin n→R := Fin.addCases (motive:=fun _ : Fin (3+2)=>Fin n→R) M G
  let W : Fin 5→R := Fin.addCases (motive:=fun _ : Fin (3+2)=>R) w (fun _ : Fin 2=>0)
  obtain ⟨a,ae⟩ := allG rfl 0
  obtain ⟨b,be⟩ := allG rfl 1
  have ab : a≠b := by
    intro h
    have e := congrArg (fun t : Fin 5=>t.val) (ae.symm.trans ((congrArg J h).trans be))
    change 3=4 at e
    omega
  have rem : ∀ a b : Fin 4,a≠b→∃ p q,p≠q ∧ p≠a ∧ p≠b ∧ q≠a ∧ q≠b ∧
      ∀ t : Fin 4,t=p∨t=q∨t=a∨t=b := by decide
  obtain ⟨p,q,pq,pa,pb,qa,qb,all⟩ := rem a b ab
  have m t (ta : t≠a) (tb : t≠b) : ∃ i : Fin 3,J t=Fin.castAdd 2 i := by
    rcases (by decide : ∀ t : Fin 5,t=0∨t=1∨t=2∨t=3∨t=4) (J t) with h|h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact (ta (Ji (h.trans ae.symm))).elim
    · exact (tb (Ji (h.trans be.symm))).elim
  obtain ⟨i,ip⟩ := m p pa pb
  obtain ⟨j,jq⟩ := m q qa qb
  have ij : i≠j := fun h=>pq (Ji (ip.trans ((congrArg (Fin.castAdd 2) h).trans jq.symm)))
  have orient (p q : Fin 4) (i j : Fin 3) (ip : J p=Fin.castAdd 2 i) (jq : J q=Fin.castAdd 2 j)
      (hi : i.val<j.val) (all : ∀ t : Fin 4,t=p∨t=q∨t=a∨t=b) :
      ∃ i j k : Fin 3,i≠j ∧ i≠k ∧ j≠k ∧ i.val<j.val ∧ w i=0 ∧ w j=0 ∧
        0<w k ∧ M k=(fun _=>0) ∧ (∀ j,y j=(fun _=>0)) ∧
        ∃ r : R,0<r ∧ ∃ u : Fin 2→R,(∀ a,0<u a) ∧
        (∀ t,M i t+r*M j t+coordinates G u t=0) ∧
        CoordinateIndependent (Fin.cases (M j) G) := by
    obtain ⟨k,ki,kj⟩ := (by decide : ∀ i j : Fin 3,∃ k,k≠i∧k≠j) i j
    let T : Fin 4→Fin 5 := Fin.cases (Fin.castAdd 2 i) (Fin.cases (Fin.castAdd 2 j) (Fin.natAdd 3))
    have inc t : ∃ u,T u=J t := by
      rcases all t with rfl|rfl|rfl|rfl
      · exact ⟨0,ip.symm⟩
      · exact ⟨1,jq.symm⟩
      · exact ⟨2,ae.symm⟩
      · exact ⟨3,be.symm⟩
    have off t : J t≠Fin.castAdd 2 k := by
      intro e
      rcases all t with rfl|rfl|rfl|rfl
      · exact ki (Fin.ext (congrArg (fun a : Fin 5=>a.val) (ip.symm.trans e).symm))
      · exact kj (Fin.ext (congrArg (fun a : Fin 5=>a.val) (jq.symm.trans e).symm))
      · have h:=congrArg (fun a : Fin 5=>a.val) (ae.symm.trans e)
        change 3=k.val at h
        have l:=k.isLt
        omega
      · have h:=congrArg (fun a : Fin 5=>a.val) (be.symm.trans e)
        change 4=k.val at h
        have l:=k.isLt
        omega
    have outside : 0<w k ∧ M k=(fun _=>0) := by
      have h : 0<W (Fin.castAdd 2 k) ∧ N (Fin.castAdd 2 k)=(fun _=>0) := Jfull rfl _ off
      simpa only [W,N,Fin.addCases_left] using h
    have iz : w i=0 := by
      have h : W (J p)=0 := zJ p
      rwa [ip,show W (Fin.castAdd 2 i)=w i by simp only [W,Fin.addCases_left]] at h
    have jz : w j=0 := by
      have h : W (J q)=0 := zJ q
      rwa [jq,show W (Fin.castAdd 2 j)=w j by simp only [W,Fin.addCases_left]] at h
    obtain ⟨_,v,vp,vz,vi⟩ := contained_full_circuit_reindex N J T Ji inc c cp dep ind
    have row0 : N (T 0)=M i := by simp only [N,T,Fin.cases_zero,Fin.addCases_left]
    have row1 : N (T 1)=M j := by
      change N (T ((0:Fin 3).succ))=M j
      simp only [N,T,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left]
    have rowG d : N (T d.succ.succ)=G d := by simp only [T,N,Fin.cases_succ,Fin.addCases_right]
    have e : (fun a : Fin 3=>N (T a.succ))=Fin.cases (M j) G :=
      funext (fun a=>Fin.cases (motive:=fun a=>N (T a.succ)=Fin.cases (M j) G a) row1 rowG a)
    let r := v 1/v 0
    let u (a : Fin 2) := v a.succ.succ/v 0
    have rp : 0<r := (dual_positive_quantities_nonzero _ _ (vp 1) (vp 0)).2.2.2
    have up d : 0<u d := (dual_positive_quantities_nonzero _ _ (vp d.succ.succ) (vp 0)).2.2.2
    refine ⟨i,j,k,by omega,Ne.symm ki,Ne.symm kj,hi,iz,jz,outside.1,outside.2,yz rfl,r,rp,u,up,?_,e ▸ vi⟩
    intro t
    have z := congrFun vz t
    change finSum (fun a=>v a*N (T a) t)=0 at z
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ] at z
    change v 0*N (T 0) t+(v 1*N (T 1) t+finSum (fun a : Fin 2=>v a.succ.succ*N (T a.succ.succ) t))=0 at z
    simp only [row0,row1,rowG] at z
    have nz : v 0≠0 := by have h:=vp 0;grind only
    have scale : u=(fun a=>(1/v 0)*v a.succ.succ) := funext (fun a=>by dsimp [u];grind only)
    rw [scale,AwgnFieldProjection.coordinates_scale]
    have q := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) nz
    have q2 := AwgnFieldToolkit.div_mul_cancel (a:=v 1) nz
    change r*v 0=v 1 at q2
    have l := congrArg (fun x:R=>x*(1/v 0)) z
    change M i t+r*M j t+(1/v 0)*finSum (fun a : Fin 2=>v a.succ.succ*G a t)=0
    grind only
  by_cases lt : i.val<j.val
  · exact orient p q i j ip jq lt all
  · exact orient q p j i jq ip (by have e : i.val≠j.val := fun eq=>ij (Fin.ext eq);omega)
      (fun t=>by rcases all t with h|h|h|h
                 · exact Or.inr (Or.inl h)
                 · exact Or.inl h
                 · exact Or.inr (Or.inr (Or.inl h))
                 · exact Or.inr (Or.inr (Or.inr h)))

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
