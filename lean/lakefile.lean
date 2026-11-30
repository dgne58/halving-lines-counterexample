import Lake
open Lake DSL

package «k30-formalization»

@[default_target]
lean_lib K30Formalization where
  roots := #[`HalvingLines, `CrossingIdentity, `K30Arithmetic, `K30Reduction,
    `MiddleGate, `MonochromaticDegrees, `BichromaticGates]
