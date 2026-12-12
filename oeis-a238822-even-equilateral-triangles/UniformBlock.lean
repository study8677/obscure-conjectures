import ScaleAdmissible

namespace EquilateralChord.UniformBlock
open Lean.Grind A401089
open PrimitivePolynomial PolynomialFrobenius RootCharacterSum CRTCharacter GramTensor GenericGram TreeReduction
open SixRootSplit ScaledTable ScaledRootLink ScaleResidue ScaleAdmissible BlockDecomposition
attribute [local instance] Semiring.natCast Ring.intCast
variable {A : Type} [CommRing A]

def rawPair (q d : Nat) (a : Int) : List Nat :=
  [(a%((q:Int)*d)).toNat, ((other q d a)%((q:Int)*d)).toNat]

def rawSix (q d : Nat) (x y z : Int) : List Nat :=
  rawPair q d x++rawPair q d y++rawPair q d z

theorem modulo_cast (q d r : Nat) (a : Int) (hq : 0<q) (hd : 0<d)
    (h : (a%((q:Int)*d)).toNat%q=r) : a%(q:Int)=(r:Int) := by
  have non : 0≤a%((q:Int)*d) := Int.emod_nonneg _ (by
    have z : 0<(q:Int)*d := Int.mul_pos (by omega) (by omega)
    omega)
  have k := congrArg (fun n : Nat=>(n:Int)) h
  have eq := Int.toNat_emod (x:=a%((q:Int)*d)) (y:=(q:Int)) non (by omega)
  rw [Int.toNat_natCast] at eq
  rw [←eq,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.emod_emod_of_dvd a (Int.dvd_mul_right _ _)] at k
  exact k

theorem pair_quotients (q d r : Nat) (p a : Int) (hq : 0<q) (hd : 0<d)
    (h : a%(q:Int)=(r:Int)) (hp : 2*(r:Int)=(q:Int)*p) (pt : p=0∨p=1) :
    (rawPair q d a).map (·/q)=indices d (scaled q p a) := by
  have hprod : 0<(q:Int)*d := Int.mul_pos (by omega) (by omega)
  have v := scaled_quotients (q:Int) (d:Int) a r p (by omega) (by omega) hp h pt
  have norm (x : Int) : (x%((q:Int)*d)).toNat/q=((x%((q:Int)*d))/(q:Int)).toNat := by
    have non : 0≤x%((q:Int)*d) := Int.emod_nonneg _ (by omega)
    have N := Int.natCast_ediv (x%((q:Int)*d)).toNat q
    rw [Int.toNat_of_nonneg non] at N
    exact congrArg Int.toNat N
  simp only [rawPair,indices,List.map_cons,List.map_nil,scaled]
  rw [norm,norm,v.1,v.2]

theorem normalized_all (q r : Nat) (L : List Nat) (h : ∀ i∈L,i%q=r) :
    normalizedTerms q r L=L.map (·/q) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [normalizedTerms,h a List.mem_cons_self,ite_true,List.map_cons]
    rw [ih (fun i hi=>h i (List.mem_cons_of_mem _ hi))]

theorem raw_uniform_classification
    (k : Int) (q d r : Nat) (hd : d=6∨d=30) (hq : 0<q) (hM : (q:Int)*d=12*k)
    (x y z : Int) (h : ValidOffsets k (x,y,z)) (hxy : x≤y) (hyz : y≤z)
    (uni : ∀ i∈rawSix q d x y z,i%q=r)
    (w : A) (root : IsExactRoot w d) (hInt : ∀ c : Int,c≠0→(c:A)≠0)
    (dom : ∀ a b : A,a*b=0→a=0∨b=0)
    (zero : sumR (normalizedTerms q r (rawSix q d x y z)) (fun i=>w^i)=0) :
    RawFamilies k x y z := by
  have posD : 0<d := by rcases hd with rfl|rfl <;> decide
  have X := modulo_cast q d r x hq posD (uni _ (by simp [rawSix,rawPair]))
  have X' := modulo_cast q d r (other q d x) hq posD (uni _ (by simp [rawSix,rawPair]))
  have Y := modulo_cast q d r y hq posD (uni _ (by simp [rawSix,rawPair]))
  have Z := modulo_cast q d r z hq posD (uni _ (by simp [rawSix,rawPair]))
  have e := common_reflection_residue (q:Int) (d:Int) x (by omega) (X.trans X'.symm)
  rw [X] at e
  obtain ⟨p,pt,pr⟩ : ∃ p : Int,(p=0∨p=1) ∧ 2*(r:Int)=(q:Int)*p := by
    rcases e with e|e
    · exact ⟨0,Or.inl rfl,by omega⟩
    · exact ⟨1,Or.inr rfl,by omega⟩
  have hd' := scaled_admissible k q d hd (by omega) hM x y z r p h hxy hyz pr X Y Z
  apply scaled_known_lifts k q d hd (by omega) hM x y z r p pr X Y Z
  apply (scaled_root_classification d hd w root hInt dom _ _ _ hd').mp
  rw [normalized_all q r _ uni,rawSix,List.map_append,List.map_append,
    pair_quotients q d r p x hq posD X pr pt,pair_quotients q d r p y hq posD Y pr pt,
    pair_quotients q d r p z hq posD Z pr pt] at zero
  exact zero


/-- Six-term concurrency either lies in the classified uniform block or
    splits into zero subsums of weights 2+4 or 3+3. -/
theorem even_raw_dichotomy (k : Nat) (hk : 0<k)
    (x y z : Int) (h : ValidOffsets k (x,y,z)) (hxy : x≤y) (hyz : y≤z)
    (w : A) (root : IsExactRoot w (6*(2*k))) (hInt : ∀ c : Int,c≠0→(c:A)≠0)
    (dom : ∀ a b : A,a*b=0→a=0∨b=0)
    (zero : sumR (rawSix ((2*k)/(Nat.gcd (2*k) 5)) (6*Nat.gcd (2*k) 5) x y z) (fun i=>w^i)=0) :
    RawFamilies k x y z ∨
      ∃ l r, (rawSix ((2*k)/(Nat.gcd (2*k) 5)) (6*Nat.gcd (2*k) 5) x y z).Perm (l++r) ∧
        sumR l (fun i=>w^i)=0 ∧ sumR r (fun i=>w^i)=0 ∧
        (l.length=2 ∨ r.length=2 ∨ l.length=3 ∧ r.length=3) := by
  let g := Nat.gcd (2*k) 5
  let q := (2*k)/g
  let d := 6*g
  let L := rawSix q d x y z
  have gpos : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgd : g∣2*k := Nat.gcd_dvd_left _ _
  have hg5 : g=1∨g=5 := prime_five.2 g (Nat.gcd_dvd_right _ _)
  have hd : d=6∨d=30 := by rcases hg5 with h|h <;> simp [d,h]
  have qpos : 0<q := Nat.div_pos (Nat.le_of_dvd (by omega) hgd) gpos
  have hM : q*d=6*(2*k) := by
    have E : q*g=2*k := Nat.div_mul_cancel hgd
    change q*(6*g)=6*(2*k)
    rw [show q*(6*g)=6*(q*g) by grind,E]
  have hM' : (q:Int)*d=12*(k:Int) := by
    have E := congrArg (fun n : Nat=>(n:Int)) hM
    push_cast at E
    omega
  have bound : ∀ j∈L, j<6*(2*k) := by
    intro j hj
    have P : 0<(q:Int)*d := Int.mul_pos (by omega) (by rcases hd with h|h <;> omega)
    have hh (a : Int) : (a%((q:Int)*d)).toNat<6*(2*k) := by
      have e := Int.emod_lt_of_pos a P
      omega
    simp only [L,rawSix,rawPair,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with ((rfl|rfl)|(rfl|rfl))|(rfl|rfl) <;> exact hh _
  have hlen : L.length=6 := rfl
  obtain ⟨hroot,H⟩ := six_powers_split_normalized_sums w (2*k) (by omega) root hInt dom L
    (by omega) bound zero
  have dec := split_modular_six w (2*k) (by omega) root hInt dom L hlen bound zero
  rcases dec with ⟨r,hr⟩|h2
  · have rLt : r<q := by
      have z := hr ((x%((q:Int)*d)).toNat) (by simp [L,rawSix,rawPair])
      rw [←z]
      exact Nat.mod_lt _ qpos
    exact Or.inl (raw_uniform_classification k q d r hd qpos hM' x y z h hxy hyz hr
      (w^q) hroot hInt dom (H r rLt))
  · exact Or.inr h2

end EquilateralChord.UniformBlock
