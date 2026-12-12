import AWGNFiveThreeSpaceCircuitRestrict
import AWGNThreeSpaceCircuitExteriorCapacity

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent finSum)

private abbrev tri5 (a b c : Fin 5) : Fin 3→Fin 5 :=
  Fin.cases a (Fin.cases b (fun _=>c))

private theorem tri5_geometry :
    ∀ a b c : Fin 5,a≠b→a≠c→b≠c→
    (∃ p q : Fin 3,p≠q ∧ (∀ t,tri5 a b c t≠Fin.natAdd 2 p) ∧ (∀ t,tri5 a b c t≠Fin.natAdd 2 q)) ∨
    (∀ t,∃ g : Fin 3,tri5 a b c t=Fin.natAdd 2 g) ∨
    (∃ p q r : Fin 3,p≠q ∧ p≠r ∧ q≠r ∧ ∃ k : Fin 2,∃ d e g : Fin 3,
      d≠e ∧ d≠g ∧ e≠g ∧ tri5 a b c p=Fin.castAdd 3 k ∧
      tri5 a b c q=Fin.natAdd 2 d ∧ tri5 a b c r=Fin.natAdd 2 e) := by decide

set_option maxHeartbeats 24000000 in
theorem pure_pair_three_space_short_triangle {n f b : Nat} (hb : b=3)
    (N : Fin (n+4)→Fin (n+7)→R) (Ni : CoordinateIndependent N)
    (M : Fin 2→Fin (n+7)→R) (G : Fin b→Fin (n+7)→R) (w : Fin 2→R) (y : Fin f→Fin (n+7)→R)
    (NM : ∀ i j,dot (N i) (M j)=0) (NG : ∀ i j,dot (N i) (G j)=0) (Gi : CoordinateIndependent G)
    (I : Fin 3→Fin (2+(b+f))) (Ii : Function.Injective I) (c : Fin 3→R) (cp : ∀ i,0<c i) :
    let V : Fin (2+(b+f))→Fin (n+7)→R := Fin.addCases M (Fin.addCases G y)
    let wt : Fin (2+(b+f))→R := Fin.addCases w (Fin.addCases (fun _ : Fin b=>(0:R)) (fun _ : Fin f=>1))
    (∀ i,wt (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    ∃ k : Fin 2,∃ d e g : Fin b,d≠e ∧ d≠g ∧ e≠g ∧ w k=0 ∧
      ∃ u : Fin 2→R,(∀ a,0<u a) ∧
      M k=(fun a=> -(coordinates (Fin.cases (G d) (fun _=>G e) : Fin 2→Fin (n+7)→R) u a)) ∧
      (∀ i,i≠k→dot (G d) (M i)=0 ∧ dot (G e) (M i)=0) ∧
      (∀ i,dot (G d) (y i)=0 ∧ dot (G e) (y i)=0) ∧ dot (G d) (G g)=0 ∧ dot (G e) (G g)=0 := by
  subst b
  intro V wt iz cz bas ex
  obtain ⟨J,Ji,zJ,dep,ind,ort,fy,_⟩ :=
    five_active_three_space_circuit_restrict rfl M w G y I Ii c iz cz bas ex (fun bad=>False.elim (by omega))
  let C : Fin 5→Fin (n+7)→R := Fin.addCases (motive:=fun _ : Fin (2+3)=>Fin (n+7)→R) M G
  let W : Fin 5→R := Fin.addCases (motive:=fun _ : Fin (2+3)=>R) w (fun _ : Fin 3=>0)
  change coordinates (fun t=>C (J t)) c=(fun _=>0) at dep
  change (∀ j,(∀ i,J i≠j)→∀ i,dot (C (J i)) (C j)=0) at ort
  change (∀ j i,dot (C (J i)) (y j)=0) at fy
  have J5 t : J t=tri5 (J 0) (J 1) (J 2) t := by
    rcases (by decide : ∀ t : Fin 3,t=0∨t=1∨t=2) t with rfl|rfl|rfl <;> rfl
  have CV i : C (Fin.castAdd 3 i)=M i := by simp only [C,Fin.addCases_left]
  have CG i : C (Fin.natAdd 2 i)=G i := by simp only [C,Fin.addCases_right]
  have WV i : W (Fin.castAdd 3 i)=w i := by simp only [W,Fin.addCases_left]
  rcases tri5_geometry (J 0) (J 1) (J 2)
    (fun e=>(by decide : (0:Fin 3)≠1) (Ji e))
    (fun e=>(by decide : (0:Fin 3)≠2) (Ji e))
    (fun e=>(by decide : (1:Fin 3)≠2) (Ji e)) with out|raw|pack
  · obtain ⟨d,e,de,od,oe⟩ := out
    let F : Fin 2→Fin 3 := Fin.cases d (fun _=>e)
    have Fi : Function.Injective F := by
      intro a b h
      rcases (by decide : ∀ t : Fin 2,t=0∨t=1) a with rfl|rfl <;>
        rcases (by decide : ∀ t : Fin 2,t=0∨t=1) b with rfl|rfl
      all_goals first | rfl | exact (de h).elim | exact (de h.symm).elim
    have no a t : J t≠Fin.natAdd 2 (F a) := by
      rw [J5]
      exact Fin.cases (motive:=fun a=>tri5 (J 0) (J 1) (J 2) t≠Fin.natAdd 2 (F a)) (od t) (fun _=>oe t) a
    have nC a b : dot (N a) (C b)=0 := Fin.addCases (motive:=fun b=>dot (N a) (C b)=0)
      (fun (b : Fin 2)=>by rw [CV];exact NM a b)
      (fun (b : Fin 3)=>by rw [CG];exact NG a b) b
    have ort' t b : dot (C (J t)) (G (F b))=0 := by
      have h : dot (C (J t)) (C (Fin.natAdd 2 (F b)))=0 := ort _ (no b) t
      rwa [CG] at h
    have cap := three_space_circuit_exterior_capacity N Ni C nC G Gi NG J (ind 0) F Fi ort'
    omega
  · classical
    let F t := Classical.choose (raw t)
    have FE t : tri5 (J 0) (J 1) (J 2) t=Fin.natAdd 2 (F t) := Classical.choose_spec (raw t)
    have Fi : Function.Injective F := fun a b h=>Ji (by rw [J5 a,J5 b,FE a,FE b,h])
    have FC t : C (J t)=G (F t) := by rw [J5,FE,CG]
    have d : coordinates (fun t=>G (F t)) c=(fun _=>0) := by simpa only [FC] using dep
    have z := independent_injective_owner_subframe G Gi F Fi c (congrFun d) 0
    have zz := cp 0
    grind only
  · obtain ⟨p,q,r,pq,pr,qr,k,d,e,g,de,dg,eg,pk,qd,re⟩ := pack
    rw [←J5] at pk qd re
    have kz : w k=0 := by have h : W (J p)=0 := zJ p; rwa [pk,WV] at h
    let perm : Fin 3→Fin 3 := Fin.cases p (Fin.cases q (fun _=>r))
    have pi : Function.Injective perm := by
      intro a b e
      rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) a with rfl|rfl|rfl <;>
        rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) b with rfl|rfl|rfl
      all_goals first | rfl | exact (pq e).elim | exact (pq e.symm).elim |
        exact (pr e).elim | exact (pr e.symm).elim | exact (qr e).elim | exact (qr e.symm).elim
    obtain ⟨v,vp,vz,_⟩ := positive_circuit_reindex (fun t=>C (J t)) c cp dep ind perm pi
    let u (a : Fin 2) := v a.succ/v 0
    have up a : 0<u a := (dual_positive_quantities_nonzero _ _ (vp a.succ) (vp 0)).2.2.2
    have mass : M k=(fun a=> -(coordinates (Fin.cases (G d) (fun _=>G e) : Fin 2→Fin (n+7)→R) u a)) := by
      funext a
      have h:=congrFun vz a
      change finSum (fun i=>v i*C (J (perm i)) a)=0 at h
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
        AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at h
      change v 0*C (J p) a+(v 1*C (J q) a+v 2*C (J r) a)=0 at h
      rw [pk,qd,re,CV,CG,CG] at h
      have no : v 0≠0 := by have h:=vp 0;grind only
      have a0 := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) no
      have a1 := AwgnFieldToolkit.div_mul_cancel (a:=v 1) no
      have a2 := AwgnFieldToolkit.div_mul_cancel (a:=v 2) no
      have m := congrArg (fun x:R=>x*(1/v 0)) h
      simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      change M k a= -(u 0*G d a+u 1*G e a)
      dsimp only [u]
      grind only
    have all t : t=p∨t=q∨t=r :=
      (by decide : ∀ p q r : Fin 3,p≠q→p≠r→q≠r→∀ t,t=p∨t=q∨t=r) p q r pq pr qr t
    have sep (a : Fin 2) (b : Fin 3) : Fin.castAdd 3 a≠Fin.natAdd 2 b := by
      intro h
      have z := congrArg (fun t : Fin 5=>t.val) h
      change a.val=2+b.val at z
      have m:=a.isLt
      omega
    have gdif (a b : Fin 3) (ne : a≠b) : Fin.natAdd 2 a≠Fin.natAdd 2 b := by
      intro eq
      have z := congrArg (fun t : Fin 5=>t.val) eq
      change 2+a.val=2+b.val at z
      exact ne (Fin.ext (by omega))
    have kdis a (ne : a≠k) t : J t≠Fin.castAdd 3 a := by
      rcases all t with rfl|rfl|rfl
      · rw [pk];exact fun h=>ne (Fin.ext (congrArg (fun t : Fin 5=>t.val) h.symm))
      · rw [qd];exact Ne.symm (sep a d)
      · rw [re];exact Ne.symm (sep a e)
    have gdis t : J t≠Fin.natAdd 2 g := by
      rcases all t with rfl|rfl|rfl
      · rw [pk];exact sep k g
      · rw [qd];exact gdif d g dg
      · rw [re];exact gdif e g eg
    exact ⟨k,d,e,g,de,dg,eg,kz,u,up,mass,
      (fun a ne=>⟨by simpa only [qd,CG,CV] using ort _ (kdis a ne) q,
        by simpa only [re,CG,CV] using ort _ (kdis a ne) r⟩),
      (fun a=>⟨by simpa only [qd,CG] using fy a q,by simpa only [re,CG] using fy a r⟩),
      (by simpa only [qd,CG] using ort _ gdis q),(by simpa only [re,CG] using ort _ gdis r)⟩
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
