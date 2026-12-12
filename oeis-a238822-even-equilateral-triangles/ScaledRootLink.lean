import ScaledTable

namespace EquilateralChord.ScaledRootLink
open Lean.Grind A401089
open PrimitivePolynomial PolynomialFrobenius RootCharacterSum CRTCharacter GramTensor GenericGram TreeReduction
open MonicRemainder FixedRootTables ScaledTable
attribute [local instance] Semiring.natCast Ring.intCast
variable {A : Type} [CommRing A]

theorem phi6_zero (x : A) (hx : IsExactRoot x 6)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) : evalInt x phi6 + x^phi6.length=0 := by
  have h3 : x^3= -1 := half_root_neg x 3 (by decide) hx dom
  have e : (x+1)*(1-x+x^2)=0 := by
    have p : (x+1)*(1-x+x^2)=x^3+1 := by grind
    rw [p,h3]
    grind
  rcases dom _ _ e with en|ep
  · have en' : x= -1 := by grind
    exfalso
    apply hx.2 2 (by decide) (by decide)
    rw [en']
    grind
  · have eq : evalInt x phi6+x^phi6.length=1-x+x^2 := by
      simp only [phi6,evalInt_cons ,List.length_cons,List.length_nil,Ring.intCast_one,Ring.intCast_neg]
      rw [show evalInt x []=0 from rfl]
      grind
    exact eq.trans ep

theorem phi6_bound : ∀ j : Fin 6, (powers phi6 j.val).all (fun a=>decide ((-6:Int)≤a∧a≤6))=true :=
  by decide +kernel

theorem key_sum_correct (d : Nat) (hd : d=6 ∨ d=30) (x : A)
    (hx : IsExactRoot x d) (hInt : ∀ c : Int, c≠0 → (c:A)≠0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (terms : List Nat) (hlen : terms.length≤6) (hB : ∀ j∈terms,j<d) :
    (terms.map (tableKey d)).sum=0 ↔ sumR terms (fun j=>x^j)=0 := by
  have es : terms.map (tableKey d)=terms.map (smallPower d) := by
    apply List.map_congr_left
    intro j hj
    exact key_agrees _ _ hd (hB j hj)
  rw [es]
  rcases hd with rfl|rfl
  · let rows := terms.map (powers phi6)
    have hRows : rows.length≤6 := by simpa [rows] using hlen
    have hLen (row : List Int) (hr : row∈rows) : row.length=phi6.length := by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
      exact powers_length _ (by decide) e
    have hBound (row : List Int) (hr : row∈rows) : PentagonRadix.Bounded 6 row := by
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
      intro i hi
      have h := List.all_eq_true.mp (phi6_bound ⟨e,hB e he⟩) i hi
      exact of_decide_eq_true h
    have hChar := sum_powers_zero_iff_vector x 6 (by decide) hx hInt dom phi6 (by decide)
      (by decide) (phi6_zero x hx dom) terms
    have hPack := PentagonRadix.encode_sum_zero_iff 128 6 phi6.length rows
      (by decide) (by decide) (by omega) hLen hBound
    change ((terms.map (fun j=>PentagonRadix.encode 128 (powers phi6 j))).sum=0 ↔ _)
    simpa only [rows,List.map_map,Function.comp_def] using hPack.trans hChar.symm
  · change ((terms.map (packedPower false 3)).sum=0 ↔ _)
    exact packed_zero_iff_root_sum false 3 (Or.inr rfl) x hx hInt dom terms (by omega) hB

theorem scaled_indices_bounded (d : Nat) (hd : 0<d) (x y z : Int) :
    ∀ j∈tripleIndices d x y z,j<d := by
  intro j h
  simp only [tripleIndices,indices,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  have H : ∀ (t:Int),(t%(d:Int)).toNat<d := by
    intro t
    have e : (0:Int)<d := by omega
    have h1 := Int.emod_nonneg t (by omega : (d:Int)≠0)
    have h2 := Int.emod_lt_of_pos t e
    omega
  rcases h with ((rfl|rfl)|(rfl|rfl)) | (rfl|rfl) <;> exact H _

theorem scaled_root_classification (d : Nat) (hd : d=6 ∨ d=30) (r : A)
    (hr : IsExactRoot r d) (hInt : ∀ c : Int, c≠0 → (c:A)≠0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) (x y z : Int) (h : domain d x y z) :
    sumR (tripleIndices d x y z) (fun a=>r^a)=0 ↔ known d x y z := by
  have e := key_sum_correct d hd r hr hInt dom (tripleIndices d x y z)
    (by simp [tripleIndices,indices]) (scaled_indices_bounded d (by rcases hd with rfl|rfl <;> decide) x y z)
  have f : ((tripleIndices d x y z).map (tableKey d)).sum =
      packedAt d x+packedAt d y+packedAt d z := by
    simp [tripleIndices,indices,packedAt]
    omega
  rw [f] at e
  exact e.symm.trans (table_classifies d hd x y z h)

end EquilateralChord.ScaledRootLink
