# Toolchain pin

The verified artifact remains pinned to Agda 2.6.4.3 and Cubical 0.7 at commit `d69d74c8da03c70325718f96d578d51b622e1dbf`. This is a reproducibility baseline, not a claim of compatibility with current releases.

Recommended single sentence for the artifact appendix:

> We pin Agda 2.6.4.3 and Cubical 0.7 to preserve the verified dependency interfaces and witness-specific computation results; compatibility with newer releases has not been tested.

The official Agda releases page identifies 2.9.0 as the latest release when read on 27 November 2026. The Cubical README lists 0.9 as compatible with Agda 2.8.0 and also lists master against 2.8.0. Its compatibility table lists 0.7 against 2.6.4 and 2.6.4.1, not explicitly 2.6.4.3; the artifact’s own clean reproduction supplies evidence for the exact patched version used here. [1] [2]

No incompatibility has been demonstrated, and no current-release build has been attempted. The paper should neither imply that 2.9.0 is incompatible nor describe the dated pin as the latest toolchain.

## References

[1]: https://github.com/agda/agda/releases "Official Agda releases, accessed 27 November 2026"
[2]: https://github.com/agda/cubical "Cubical Agda library official README compatibility table, accessed 27 November 2026"
