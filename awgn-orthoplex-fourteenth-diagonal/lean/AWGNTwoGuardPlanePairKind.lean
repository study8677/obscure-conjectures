import AWGNFourIndexedOpposedExterior
import AWGNIndependentOrthogonalCons
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)

set_option maxHeartbeats 17000000 in
theorem two_guard_plane_pair_kind {n f : Nat}
    (N : Fin (n+5)→Fin (n+7)→R) (Ni : CoordinateIndependent N)
    (M G : Fin 2→Fin (n+7)→R) (w : Fin 2→R) (y : Fin f→Fin (n+7)→R)
    (Gi : CoordinateIndependent G) (Ng : ∀ a b,dot (N a) (G b)=0)
    (Nm : ∀ a b,dot (N a) (M b)=0) (Mn : ∀ b,w b=0→∃ a,M b a≠0) :
    let V : Fin 4→Fin (n+7)→R := Fin.addCases (motive:=fun _ : Fin (2+2)=>Fin (n+7)→R) M G
    let g : Fin 4→R := Fin.addCases (motive:=fun _ : Fin (2+2)=>R) w (fun _ : Fin 2=>0)
    (∃ i j : Fin 4,i≠j ∧ CompactIndexedOpposedExterior V g y i j) →
    ∃ i j : Fin 2,w i=0 ∧ ∃ r : R,0<r ∧ (∀ a,M i a+r*G j a=0) ∧
      (∀ a,a≠i→dot (G j) (M a)=0) ∧
      (∀ a,a≠j→dot (G j) (G a)=0) ∧ (∀ a,dot (G j) (y a)=0) := by
  intro V g pack
  let A : Fin 2→Fin 4 := Fin.castAdd 2
  let B : Fin 2→Fin 4 := Fin.natAdd 2
  have VA a : V (A a)=M a := by simp only [V,A,Fin.addCases_left]
  have VB a : V (B a)=G a := by simp only [V,B,Fin.addCases_right]
  have WA a : g (A a)=w a := by simp only [g,A,Fin.addCases_left]
  have sep (a b : Fin 2) : A a≠B b := by
    intro e
    have h := congrArg (fun t : Fin 4=>t.val) e
    change a.val=2+b.val at h
    have l:=a.isLt
    omega
  obtain ⟨i,j,ne,opp⟩ := pack
  have kind a : (∃ b,a=A b)∨∃ b,a=B b :=
    Fin.addCases (motive:=fun a=>(∃ b,a=A b)∨∃ b,a=B b) (fun b=>Or.inl ⟨b,rfl⟩) (fun b=>Or.inr ⟨b,rfl⟩) a
  have mixed (i j : Fin 2) (H : CompactIndexedOpposedExterior V g y (A i) (B j)) :
      ∃ i j : Fin 2,w i=0 ∧ ∃ r : R,0<r ∧ (∀ a,M i a+r*G j a=0) ∧
        (∀ a,a≠i→dot (G j) (M a)=0) ∧
        (∀ a,a≠j→dot (G j) (G a)=0) ∧ (∀ a,dot (G j) (y a)=0) := by
    obtain ⟨iz,_,r,rp,rel,ex,fy⟩ := H
    exact ⟨i,j,by simpa only [WA] using iz,r,rp,by simpa only [VA,VB] using rel,
      (fun u h=>by simpa only [VA,VB] using
        (ex (A u) (fun e=>h (Fin.ext (congrArg (fun t : Fin 4=>t.val) e))) (sep u j)).2),
      (fun u h=>by simpa only [VB] using
        (ex (B u) (Ne.symm (sep i u)) (fun e=>h (Fin.ext (by
          have v:=congrArg (fun t : Fin 4=>t.val) e
          change 2+u.val=2+j.val at v;omega)))).2),
      (fun u=>by simpa only [VB] using (fy u).2)⟩
  rcases kind i with ⟨p,rfl⟩|⟨p,rfl⟩ <;> rcases kind j with ⟨q,rfl⟩|⟨q,rfl⟩
  · obtain ⟨pz,_,_,_,_,ext,_⟩ := opp
    obtain ⟨u,nz⟩ := Mn p (by simpa only [WA] using pz)
    have pp : 0<dot (M p) (M p) := by
      have nn := AwgnFieldProjection.dot_self_nonneg (M p)
      apply Classical.byContradiction
      intro no
      exact nz (AwgnFieldProjection.dot_self_eq_zero (M p) (by grind only) u)
    let N' : Fin ((n+5)+1)→Fin (n+7)→R := Fin.cases (M p) N
    have ni : CoordinateIndependent N' :=
      independent_orthogonal_cons (M p) N pp Ni (fun a=>(dot_comm _ _).trans (Nm a p))
    have og a : dot (M p) (G a)=0 := by
      simpa only [VA,VB] using (ext (B a) (Ne.symm (sep p a)) (Ne.symm (sep q a))).1
    have cross a b : dot (N' a) (G b)=0 := Fin.cases (motive:=fun a=>dot (N' a) (G b)=0) (og b) (Ng · b) a
    have dim := AwgnFieldProjection.ambient_dimension_bound _
      (AwgnFieldProjection.independent_orthogonal_join N' G ni Gi cross)
    omega
  · exact mixed p q opp
  · exact mixed q p opp.swap
  · have pq : p≠q := fun e=>ne (congrArg B e)
    obtain ⟨_,_,r,rp,eq,_,_⟩ := opp
    have ee t : G p t+r*G q t=0 := by simpa only [VB] using eq t
    let a : Fin 2→R := Fin.cases 1 (fun _=>r)
    let D : Fin 2→Fin 2 := Fin.cases p (fun _=>q)
    have di : Function.Injective D := by
      intro i j e
      rcases (by decide : ∀ a : Fin 2,a=0∨a=1) i with rfl|rfl <;>
        rcases (by decide : ∀ a : Fin 2,a=0∨a=1) j with rfl|rfl
      all_goals first | rfl | exact (pq e).elim | exact (pq e.symm).elim
    have h := independent_injective_owner_subframe G Gi D di a (fun t=>by
      change AwgnFieldProjection.finSum (fun u=>a u*G (D u) t)=0
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
        AwgnFieldToolkit.add_zero]
      change (1:R)*G p t+r*G q t=0
      simpa only [Lean.Grind.Semiring.one_mul] using ee t) 0
    change (1:R)=0 at h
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
