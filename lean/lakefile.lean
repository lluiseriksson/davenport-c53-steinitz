import Lake
open Lake DSL

package davenportC53 where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib DavenportC53 where
  roots := #[`DavenportC53]
