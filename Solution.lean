module

public import GorensteinSymmetry

@[expose] public section

universe u

/-- For every field, a finite-dimensional algebra has finite left regular
injective dimension and infinite right regular injective dimension. -/
theorem GorensteinSymmetry.Challenge.allFieldsRefutation :
    GorensteinSymmetry.AllFieldsRefutation.{u} :=
  GorensteinSymmetry.allFieldsRefutation
