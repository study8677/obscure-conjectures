import AWGNRestrictedFrameProfile
import AWGNEnlargeOwnerProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_single CoordinateIndependent)

theorem independent_pullback_indices_injective {r n d : Nat}
    (W : Fin n→Fin d→R) (p : Fin r→Fin n)
    (h : CoordinateIndependent (fun i=>W (p i))) :
    ∀ i j,p i=p j→i=j := by
  classical
  intro i j pu
  by_cases e : i=j
  · exact e
  · exfalso
    let a : Fin r→R := fun k=>(if k=i then 1 else 0)-(if k=j then 1 else 0)
    have z (l : Fin d) : finSum (fun k=>a k*W (p k) l)=0 := by
      have E : (fun k=>a k*W (p k) l)=
          (fun k=>(if k=i then W (p i) l else 0)-(if k=j then W (p j) l else 0)) := by
        funext k
        by_cases A : k=i <;> by_cases B : k=j <;>
          simp [a,A,B] <;> grind only
      rw [E,AwgnFieldProjection.finSum_sub,finSum_single,finSum_single,pu]
      grind only
    have Z := h a z i
    simp [a,e] at Z
    grind only

theorem independent_left_rows {m n d : Nat} (W : Fin (m+n)→Fin d→R)
    (h : CoordinateIndependent W) : CoordinateIndependent (fun i : Fin m=>W (Fin.castAdd n i)) := by
  intro c hz i
  let w : Fin (m+n)→R := Fin.addCases c (fun _ : Fin n=>0)
  have E j : finSum (fun i=>w i*W i j)=0 := by
    rw [AwgnFieldProjection.finSum_partition]
    simp only [w,Fin.addCases_left,Fin.addCases_right,AwgnFieldToolkit.zero_mul,
      AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
    exact hz j
  simpa only [w,Fin.addCases_left] using h w E (Fin.castAdd n i)

/-- Partition the actual owner rows into the pair, the singleton and
the exterior. The union is the prefix of the same bijection at all times. -/
theorem second_union_owner_frame {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (o : Fin n→CentroidBlock m) (A : Fin 2→CentroidBlock m) (B : CentroidBlock m)
    (dis : ∀ i,B≠A i) :
    ∃ r b f : Nat, ∃ p : Fin ((r+b)+f)→Fin n, ∃ ρ : Fin r→Fin 2,
      (∀ i j,p i=p j→i=j) ∧
      (∀ i,o (p (triA i))=A (ρ i)) ∧ (∀ i,o (p (triB i))=B) ∧
      (∀ i,(∃ j,o i=A j)→∃ j,p (triA j)=i) ∧
      (∀ i,o i=B→∃ j,p (triB j)=i) ∧
      (∀ i,∀ j,o (p (triF i))≠A j) ∧ (∀ i,o (p (triF i))≠B) ∧
      (∀ t,CoordinateIndependent (fun i : Fin (r+b)=>W t (p (Fin.castAdd f i)))) := by
  classical
  let SA := fun i=>decide (∃ j,o i=A j)
  let SB := fun i=>decide (o i=B)
  obtain ⟨r,b,f,p,q,eq,hp,hq,ha,hb,hf⟩ := finite_row_owners_three_groups SA SB
  have Ayes i : ∃ j,o (p (triA i))=A j := of_decide_eq_true (ha i)
  let ρ := fun i=>Classical.choose (Ayes i)
  have Aown i : o (p (triA i))=A (ρ i) := Classical.choose_spec (Ayes i)
  have Bown i : o (p (triB i))=B := of_decide_eq_true (hb i).2
  have extA (i : Fin f) (j : Fin 2) : o (p (triF i))≠A j := by
    intro E
    have P : SA (p (triF i))=true := decide_eq_true ⟨j,E⟩
    rw [(hf i).1] at P
    contradiction
  have extB (i : Fin f) : o (p (triF i))≠B := by
    intro E
    have P : SB (p (triF i))=true := decide_eq_true E
    rw [(hf i).2] at P
    contradiction
  have coverA (j : Fin ((r+b)+f)) (h : ∃ i,o (p j)=A i) : ∃ k,p (triA k)=p j := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j h
    · refine Fin.addCases (fun i _=>⟨i,rfl⟩) (fun i h=>?_) i
      obtain ⟨l,L⟩ := h
      have E := Bown i
      exact False.elim (dis l (E.symm.trans L))
    · rintro ⟨l,L⟩
      exact False.elim (extA i l L)
  have coverB (j : Fin ((r+b)+f)) (h : o (p j)=B) : ∃ k,p (triB k)=p j := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j h
    · refine Fin.addCases (fun i h=>?_) (fun i _=>⟨i,rfl⟩) i
      exact False.elim (dis (ρ i) (h.symm.trans (Aown i)))
    · intro h
      exact False.elim (extB i h)
  refine ⟨r,b,f,p,ρ,fun i j h=>by rw [←hp i,←hp j,h], Aown,Bown,?_,?_,extA,extB,?_⟩
  · intro i h
    obtain ⟨k,E⟩ := coverA (q i) (by rwa [hq])
    exact ⟨k,E.trans (hq i)⟩
  · intro i h
    obtain ⟨k,E⟩ := coverB (q i) (by rwa [hq])
    exact ⟨k,E.trans (hq i)⟩
  · intro t
    exact independent_left_rows _ (orthogonal_residual_reindex_size eq _ p q hp hq (hW t)).choose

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
