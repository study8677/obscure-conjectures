import AWGNFourteenthRankThreeCircuitExteriorGuardCapacity
import AWGNIndexedSimplexWeights
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

private abbrev triangleRow (a b c : Fin 6) : Fin 3→Fin 6 := Fin.cases a (Fin.cases b (fun _=>c))

private theorem triangle_mixed_permutation :
    ∀ a b c : Fin 6,a≠b→a≠c→b≠c→(∃ i, (triangleRow a b c i).val<3)→
      (∃ i,3≤(triangleRow a b c i).val)→
      ∃ p q r : Fin 3,p≠q∧p≠r∧q≠r∧(triangleRow a b c p).val<3∧
        3≤(triangleRow a b c r).val := by decide

theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_triangle_shape {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=3) (hb : B.b=3) (ha : B.a=3)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (I : Fin 3→Fin (B.q+(B.b+f))) (Ii : Function.Injective I) (c : Fin 3→R) (cp : ∀ i,0<c i) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R := Fin.addCases
      (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    let g : Fin (B.q+(B.b+f))→R := Fin.addCases
      (fun a=>(P.cov a).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    (∀ i,g (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    ∃ p q r : Fin 3,p≠q ∧ p≠r ∧ q≠r ∧
      (∃ i : Fin B.q,I p=Fin.castAdd (B.b+f) i) ∧
      (∃ d : Fin B.b,I r=Fin.natAdd B.q (Fin.castAdd f d)) ∧
      ((∃ j : Fin B.q,I q=Fin.castAdd (B.b+f) j) ∨
        (∃ e : Fin B.b,I q=Fin.natAdd B.q (Fin.castAdd f e))) := by
  intro V g iz eq bas ort
  classical
  have split (x : Fin (B.q+(B.b+f))) (xz : g x=0) :
      (∃ i : Fin B.q,x=Fin.castAdd (B.b+f) i) ∨
      (∃ d : Fin B.b,x=Fin.natAdd B.q (Fin.castAdd f d)) := by
    revert xz
    refine Fin.addCases (motive:=fun x=>g x=0→
      (∃ i : Fin B.q,x=Fin.castAdd (B.b+f) i) ∨ (∃ d : Fin B.b,x=Fin.natAdd B.q (Fin.castAdd f d))) ?_ ?_ x
    · exact fun i _=>Or.inl ⟨i,rfl⟩
    · intro a
      refine Fin.addCases (motive:=fun a=>g (Fin.natAdd B.q a)=0→
        (∃ i : Fin B.q,Fin.natAdd B.q a=Fin.castAdd (B.b+f) i) ∨
        (∃ d : Fin B.b,Fin.natAdd B.q a=Fin.natAdd B.q (Fin.castAdd f d))) ?_ ?_ a
      · exact fun d _=>Or.inr ⟨d,rfl⟩
      · intro b eq
        have bad : (1:R)=0 := by simpa only [g,Fin.addCases_right] using eq
        grind only
  have lt6 t : (I t).val<6 := by
    rcases split (I t) (iz t) with ⟨i,ei⟩|⟨d,ed⟩
    · rw [ei];have a:=i.isLt;change i.val<6;omega
    · rw [ed];have a:=d.isLt;change B.q+d.val<6;omega
  let v₆ (t : Fin 3) : Fin 6 := ⟨(I t).val,lt6 t⟩
  have vi : Function.Injective v₆ := fun a b e=>Ii (Fin.ext (congrArg (fun a : Fin 6=>a.val) e))
  have ve t : v₆ t=triangleRow (v₆ 0) (v₆ 1) (v₆ 2) t := by
    rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) t with rfl|rfl|rfl <;> rfl
  have lo : ∃ t,(v₆ t).val<3 := by
    apply Classical.byContradiction
    intro no
    apply (B.circuit_not_all_raw_guards P y I Ii c cp eq)
    intro t
    rcases split (I t) (iz t) with ⟨i,ei⟩|o
    · have a:=i.isLt
      have e := congrArg (fun x : Fin (B.q+(B.b+f))=>x.val) ei
      change (v₆ t).val=i.val at e
      exact (no ⟨t,by omega⟩).elim
    · exact o
  have hi : ∃ t,3≤(v₆ t).val := by
    apply Classical.byContradiction
    intro no
    let G : Fin 3→Fin B.b := Fin.cast hb.symm
    have Gi : Function.Injective G := fun a b e=>Fin.ext (congrArg (fun a : Fin B.b=>a.val) e)
    have out d u : I u≠Fin.natAdd B.q (Fin.castAdd f (G d)) := by
      intro eq
      have e := congrArg (fun a : Fin (B.q+(B.b+f))=>a.val) eq
      change (v₆ u).val=B.q+(G d).val at e
      exact no ⟨u,by omega⟩
    have cap := B.rank_three_circuit_exterior_guard_capacity ha P y yl I (bas 0) ort G Gi out
    omega
  obtain ⟨p,q,r,pq,pr,qr,lp,hr⟩ := triangle_mixed_permutation (v₆ 0) (v₆ 1) (v₆ 2)
    (fun e=>(by decide : (0:Fin 3)≠1) (vi e)) (fun e=>(by decide : (0:Fin 3)≠2) (vi e))
    (fun e=>(by decide : (1:Fin 3)≠2) (vi e))
    (lo.imp (fun i h=>by rw [←ve];exact h)) (hi.imp (fun i h=>by rw [←ve];exact h))
  rw [←ve] at lp hr
  have pC : ∃ i : Fin B.q,I p=Fin.castAdd (B.b+f) i := by
    rcases split (I p) (iz p) with ok|⟨d,e⟩
    · exact ok
    · have he := congrArg (fun a : Fin (B.q+(B.b+f))=>a.val) e
      change (v₆ p).val=B.q+d.val at he
      omega
  have rD : ∃ d : Fin B.b,I r=Fin.natAdd B.q (Fin.castAdd f d) := by
    rcases split (I r) (iz r) with ⟨i,e⟩|ok
    · have he := congrArg (fun a : Fin (B.q+(B.b+f))=>a.val) e
      change (v₆ r).val=i.val at he
      have a:=i.isLt
      omega
    · exact ok
  exact ⟨p,q,r,pq,pr,qr,pC,rD,split _ (iz q)⟩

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
