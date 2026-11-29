# Version Timestamp — v1.1.0

This file records, for the archived artifact, both the time carried inside the file and a set of
independently verifiable external anchors. It exists so that the modification time of this version
can be established without relying on the authors' own statement.

## Artifact

| Field | Value |
| --- | --- |
| File | `Fair_Lotteries_Global_Efficiency_EN.pdf` |
| Size | 424,605 bytes |
| Pages | 14 |
| SHA-256 | `3028a8f9595c295a294f04f68c725c41de2de7a04018d40d72c504645678f55a` |
| Title (PDF metadata) | Fair Lotteries and Global Efficiency in Competitive Networks |
| PDF `CreationDate` | 2026-11-29T15:19:37Z |
| PDF `ModDate` | 2026-11-29T15:19:37Z |
| Producer | Skia/PDF m158 (browser print) |

## Anchors

Each of the following can be checked independently, and none of them is under the authors' control
except the first.

1. **Content hash.** `MANIFEST.sha256` lists the SHA-256 of every file in this release. Verify a
   local copy with `sha256sum -c MANIFEST.sha256`. Any change to the PDF, however small, changes the
   hash.

2. **Git history.** The commit that introduced this file, and the annotated tag `v1.1.0` pointing at
   it. The author and committer dates are part of the commit object and are therefore covered by the
   commit identifier: editing a date changes the hash. This makes backdating visible, though not
   impossible.

3. **GitHub release.** `https://github.com/aldrichwang0523/network-fair-lottery/releases/tag/v1.1.0`.
   The release creation time is stamped by GitHub's servers, not by the author.

4. **Zenodo archive.** Concept DOI `10.5281/zenodo.24652235`; the version DOI for this release is
   displayed on the Zenodo record page. Zenodo stamps the deposit server-side and registers the DOI
   with DataCite, which publishes a registered publication date.

Anchors 3 and 4 are third-party timestamps. They cannot be produced retroactively by the author, and
they must necessarily fall at or after the commit time, so together they bracket the modification
time from above.

## If a cryptographic proof of existence is required

Take the SHA-256 above and run

```
ots stamp Fair_Lotteries_Global_Efficiency_EN.pdf
```

OpenTimestamps anchors the hash in the Bitcoin blockchain and returns a proof that can be verified
offline (`ots verify`). This removes reliance on any party involved in this repository, including
GitHub and Zenodo. The proof should be created as soon as the version is final, since the timestamp
of the anchor is what makes it useful.
