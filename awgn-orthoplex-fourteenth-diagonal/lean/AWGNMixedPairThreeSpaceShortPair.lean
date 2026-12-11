import AWGNFiveThreeSpaceCircuitRestrict
import AWGNFinitePositiveCircuitReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 21000000 in
theorem mixed_pair_three_space_short_pair {n f : Nat}
    (M : Fin 3→Fin n→R) (G : Fin 2→Fin n→R) (w : Fin 3→R) (y : Fin f→Fin n→R)
    (Gi : CoordinateIndependent G)
    (I : Fin 2→Fin (3+(2+f))) (Ii : Function.Injective I) (c : Fin 2→R) (cp : ∀ i,0<c i) :
    let V : Fin (3+(2+f))→Fin n→R := Fin.addCases M (Fin.addCases G y)
    let wt : Fin (3+(2+f))→R := Fin.addCases w (Fin.addCases (fun _ : Fin 2=>(0:R)) (fun _ : Fin f=>1))
    (∀ i,wt (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    let A : Fin 5→Fin n→R := Fin.addCases (motive:=fun _ : Fin (3+2)=>Fin n→R) M G
    let W : Fin 5→R := Fin.addCases (motive:=fun _ : Fin (3+2)=>R) w (fun _ : Fin 2=>0)
    ∃ a : Fin 3,∃ b : Fin 5,(Fin.castAdd 2 a).val<b.val ∧ w a=0 ∧ W b=0 ∧
      ∃ r : R,0<r ∧ (∀ j,M a j+r*A b j=0) ∧
        (∀ j,j≠Fin.castAdd 2 a→j≠b→dot (M a) (A j)=0 ∧ dot (A b) (A j)=0) ∧
        (∀ j,dot (M a) (y j)=0 ∧ dot (A b) (y j)=0) := by
  intro V wt iz cz bas ex A W
  obtain ⟨J,Ji,zJ,dep,ind,ort,fy,_⟩ :=
    five_active_three_space_circuit_restrict rfl M w G y I Ii c iz cz bas ex (fun h=>False.elim (by omega))
  change (∀ t,W (J t)=0) at zJ
  change coordinates (fun t=>A (J t)) c=(fun _=>0) at dep
  change (∀ t,CoordinateIndependent (fun u=>A (J (omitFamilyIndex t u)))) at ind
  change (∀ j,(∀ t,J t≠j)→∀ t,dot (A (J t)) (A j)=0) at ort
  change (∀ j t,dot (A (J t)) (y j)=0) at fy
  have orient (p q : Fin 2) (a : Fin 3) (p0 : J p=Fin.castAdd 2 a) (pq : p≠q) (ord : a.val<(J q).val) :
      ∃ a : Fin 3,∃ b : Fin 5,(Fin.castAdd 2 a).val<b.val ∧ w a=0 ∧ W b=0 ∧
        ∃ r : R,0<r ∧ (∀ j,M a j+r*A b j=0) ∧
          (∀ j,j≠Fin.castAdd 2 a→j≠b→dot (M a) (A j)=0 ∧ dot (A b) (A j)=0) ∧
          (∀ j,dot (M a) (y j)=0 ∧ dot (A b) (y j)=0) := by
    let P : Fin 2→Fin 2 := Fin.cases p (fun _=>q)
    have Pi : Function.Injective P := by
      intro a b h
      rcases (by decide : ∀ t : Fin 2,t=0∨t=1) a with rfl|rfl <;>
        rcases (by decide : ∀ t : Fin 2,t=0∨t=1) b with rfl|rfl
      all_goals first | rfl | exact (pq h).elim | exact (pq h.symm).elim
    obtain ⟨u,up,uc,_⟩ := positive_circuit_reindex (fun t=>A (J t)) c cp dep ind P Pi
    have am : A (J p)=M a := by rw [p0];simp only [A,Fin.addCases_left]
    have wm : w a=0 := by have h:=zJ p;simpa only [p0,W,Fin.addCases_left] using h
    let r := u 1/u 0
    have rp : 0<r := (dual_positive_quantities_nonzero _ _ (up 1) (up 0)).2.2.2
    refine ⟨a,J q,ord,wm,zJ q,r,rp,?_,?_,?_⟩
    · intro t
      have h:=congrFun uc t
      change AwgnFieldProjection.finSum (fun j=>u j*A (J (P j)) t)=0 at h
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
        AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at h
      change u 0*A (J p) t+u 1*A (J q) t=0 at h
      rw [am] at h
      have nz : u 0≠0 := by have h:=up 0;grind only
      have a0 := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) nz
      have a1 := AwgnFieldToolkit.div_mul_cancel (a:=u 1) nz
      have e := congrArg (fun x:R=>x*(1/u 0)) h
      dsimp only [r]
      grind only
    · intro j ja jb
      have outside a : J a≠j := by
        rcases (by decide : ∀ p q : Fin 2,p≠q→∀ a,a=p∨a=q) p q pq a with rfl|rfl
        · exact fun e=>ja (e.symm.trans p0)
        · exact Ne.symm jb
      exact ⟨by simpa only [am] using ort j outside p,ort j outside q⟩
    · exact fun j=>⟨by simpa only [am] using fy j p,fy j q⟩
  have route : ∀ p q : Fin 5,p≠q→
    (∃ a : Fin 3,p=Fin.castAdd 2 a ∧ a.val<q.val) ∨
    (∃ a : Fin 3,q=Fin.castAdd 2 a ∧ a.val<p.val) ∨
    (∃ g h : Fin 2,g≠h ∧ p=Fin.natAdd 3 g ∧ q=Fin.natAdd 3 h) := by decide
  rcases route (J 0) (J 1) (fun h=>(by decide : (0:Fin 2)≠1) (Ji h)) with
    ⟨a,x,y⟩|⟨a,x,y⟩|⟨g,h,gh,x,y⟩
  · exact orient 0 1 a x (by decide) y
  · exact orient 1 0 a x (by decide) y
  · let F : Fin 2→Fin 2 := Fin.cases g (fun _=>h)
    have Fi : Function.Injective F := by
      intro a b e
      rcases (by decide : ∀ t : Fin 2,t=0∨t=1) a with rfl|rfl <;>
        rcases (by decide : ∀ t : Fin 2,t=0∨t=1) b with rfl|rfl
      all_goals first | rfl | exact (gh e).elim | exact (gh e.symm).elim
    have jg t : A (J t)=G (F t) := by
      rcases (by decide : ∀ t : Fin 2,t=0∨t=1) t with rfl|rfl
      · rw [x];simp only [A,F,Fin.cases_zero,Fin.addCases_right]
      · rw [y];change A (Fin.natAdd 3 h)=G h;simp only [A,Fin.addCases_right]
    have z := independent_injective_owner_subframe G Gi F Fi c
      (fun j=>congrFun (show coordinates (fun t=>G (F t)) c=(fun _=>0) by simpa only [jg] using dep) j) 0
    have p:=cp 0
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
