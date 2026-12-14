import CountIndex1155
namespace Recovery1155

abbrev Residual := Nat×Nat×Nat
abbrev Cut := Nat×Nat×Nat×Nat
def cutL (u : Cut) := u.1
def cutM (u : Cut) := u.2.1
def cutK (u : Cut) := u.2.2.1
def cutH (u : Cut) := u.2.2.2
def cutCandidates (d e : Nat) (c : Cut) : List Residual :=
  ((List.range' (cutL c) (cutM c-cutL c) ++ List.range' (cutK c) (cutH c-cutK c)).filter
    (fun i=>!(d==e && i==0))).map (fun i=>(d,e,i))
def rowCandidates (d : Nat) (row : List Cut) :=
  row.zipIdx.flatMap (fun ⟨c,j⟩=>cutCandidates d (d+j) c)

theorem rowCandidate_cover (d e i : Nat) (row : List Cut) (c : Cut)
    (de : d≤e) (eq : row[e-d]?=some c) (ne : ¬(d=e∧i=0))
    (hi : (cutL c≤i ∧ i<cutM c) ∨ (cutK c≤i ∧ i<cutH c)) :
    (d,e,i)∈rowCandidates d row := by
  apply List.mem_flatMap.mpr
  have r (l h i : Nat) (g : l≤i ∧ i<h) : i∈List.range' l (h-l) :=
    List.mem_range'_1.mpr ⟨g.1,by have := g.2;omega⟩
  refine ⟨(c,e-d),List.mk_mem_zipIdx_iff_getElem?.mpr eq,?_⟩
  have hde : d+(e-d)=e := by omega
  change (d,e,i)∈cutCandidates d (d+(e-d)) c
  rw [hde]
  apply List.mem_map.mpr
  refine ⟨i,List.mem_filter.mpr ⟨List.mem_append.mpr ?_,?_⟩,rfl⟩
  · exact hi.elim (fun H=>Or.inl (r _ _ _ H)) (fun H=>Or.inr (r _ _ _ H))
  · by_cases h : d=e
    · have h' : i≠0 := fun t=>ne ⟨h,t⟩
      simp [h,h']
    · simp [h]

#print axioms rowCandidate_cover
end Recovery1155
