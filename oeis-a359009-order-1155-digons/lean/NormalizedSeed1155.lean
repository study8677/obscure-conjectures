import ResidualExclusion1155
import FastAllOrder1155
import FastAllY1155

namespace Recovery1155
open IntCap AwgnCompletion Lean.Grind A359Topology A359AllOrder
open N1155
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 5500000

def AllShellArithmetic1155 : Prop :=
  ∀ r : PackedRow,r∈allRows→rootRowOK r.d r.row=true

theorem allRows_at1155 (d : Nat) (dp : 0<d) (dh : d≤577) :
    ∃ r : PackedRow,r∈allRows ∧ r.d=d := by
  have idx : d-1<577 := by omega
  have N := congrArg (fun l : List Nat=>l[d-1]?) certifiedRowIndex
  change (allRows.map PackedRow.d)[d-1]?=(List.range' 1 577)[d-1]? at N
  rw [List.getElem?_map,List.getElem?_range' idx] at N
  cases e : allRows[d-1]? with
  | none => simp [e] at N
  | some r =>
    rw [e] at N
    have h := Option.some.inj N
    change r.d=1+1*(d-1) at h
    exact ⟨r,List.mem_of_getElem? e,by omega⟩

theorem chartDigon_is_seed_pair1155 (rows : AllShellArithmetic1155)
    (P : Polygon 1155) (n : (frame P.gen).normSq≠0)
    (S : Covers seedBox (P.gen.scalePow (seedScale:R))) (F : PlaneSet) (D : GraphDigon P.gen F) :
    ∃ k f, Nonempty (ChartPairCorners1155 P.gen ((orbitHomeo P.gen k f P.unit n).image F)
      (0,22) (214,1153)) := by
  obtain ⟨d,e,i,k,f,dp,de,eb,ib,⟨W⟩⟩ := graphDigon_normalized_1155 P n F D
  let G := (orbitHomeo P.gen k f P.unit n).image F
  have ne : ¬(d=e∧i=0) := by
    rintro ⟨rfl,rfl⟩
    have h : normalizedOther1155 d d 0=(0,d) := by
      unfold normalizedOther1155 unphase
      dsimp only
      have v : ((d+d)%2+2*0+d+2310-d)/2%1155=0 := by omega
      rw [v]
      have q : (0+d)%1155=d := by omega
      rw [q];simp
    have U := W.distinct
    rw [h] at U
    exact U rfl
  obtain ⟨r,mem,rD⟩ := allRows_at1155 d dp (by omega)
  have rOK : rootRowOK d r.row=true := rD ▸ rows r mem
  obtain ⟨c,h,cert⟩ := rootRowOK_each rOK de eb
  have Z := chart_shell_survivor1155 P n S phase_boxes_strict1155 phase_boxes_ypos1155 d e i dp de eb ib c cert G W
  have key := certifiedResiduals_cover d e i r mem de rD c h ne Z
  obtain ⟨a,b⟩ := residual_forces_seed1155 P n S d e i key W
  rw [a,b] at W
  exact ⟨k,f,⟨W⟩⟩

#print axioms chartDigon_is_seed_pair1155
end Recovery1155
