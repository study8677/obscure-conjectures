import AWGNPhysicalCanonicalReindex

namespace AwgnCompletion

theorem finite_predicate_to_prefix {n : Nat} (f : Fin n→Bool) :
    ∃ k : Nat,∃ p q : Fin n→Fin n,
      (∀ i,q (p i)=i) ∧ (∀ i,p (q i)=i) ∧ k≤n ∧ (∀ i,f (p i)=true ↔ i.val<k) := by
  classical
  let a := (List.finRange n).filter f
  let b := (List.finRange n).filter (fun i=> !(f i))
  let l := a++b
  have hp : l.Perm (List.finRange n) := List.filter_append_perm f (List.finRange n)
  have len : l.length=n := hp.length_eq.trans List.length_finRange
  have nd : l.Nodup := hp.symm.nodup (List.nodup_finRange n)
  let p := fun i : Fin n=>l.get (Fin.cast len.symm i)
  have sur (i : Fin n) : ∃ j : Fin n,p j=i := by
    obtain ⟨j,H⟩ := List.mem_iff_get.mp (hp.symm.subset (List.mem_finRange i))
    exact ⟨Fin.cast len j,H⟩
  let q := fun i=>Classical.choose (sur i)
  have hq i := Classical.choose_spec (sur i)
  have hl (i j : Fin n) (H : p i=p j) : i=j := by
    have E : Fin.cast len.symm i=Fin.cast len.symm j := AwgnFieldProjection.listGet_inj l nd _ _ H
    exact Fin.ext (congrArg (fun j : Fin l.length=>j.val) E)
  have le : a.length≤n := by
    change (a++b).length=n at len
    rw [List.length_append] at len
    omega
  refine ⟨a.length,p,q,fun i=>hl _ _ (hq (p i)),hq,le,fun i=>?_⟩
  have lower (H : i.val<a.length) : f (p i)=true := by
    have E : p i=a[i.val]'H := by
      change (a++b)[i.val]'_=a[i.val]'H
      rw [List.getElem_append_left H]
    rw [E]
    exact (List.mem_filter.mp (List.getElem_mem H)).2
  have upper (H : ¬i.val<a.length) : f (p i)=false := by
    have len' : a.length+b.length=n := by simpa [l] using len
    have B : i.val-a.length<b.length := by have J:=i.isLt;omega
    have E : p i=b[i.val-a.length]'B := by
      change (a++b)[i.val]'_=b[i.val-a.length]'B
      rw [List.getElem_append_right (by omega)]
    rw [E]
    have F := (List.mem_filter.mp (List.getElem_mem B)).2
    change (!f (b[i.val-a.length]'B))=true at F
    simpa only [Bool.not_eq_true'] using F
  constructor
  · intro G
    by_cases H : i.val<a.length
    · exact H
    · have Q := upper H
      rw [G] at Q
      contradiction
  · exact lower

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
