# ARM64 HHVM runtime

A tag such as `hhvm-runtime-v1` on a commit of `muglug/hhvm` master starts **Publish ARM64 HHVM runtime**. GitHub authenticates with OIDC. AWS CodeBuild compiles HHVM and the Rust Hack typechecker from the same revision on ARM64 and publishes them to private ECR in the HHVM builds account. The Ubuntu image provides `hhvm` and `hh check`, including the checker's built-in Hack declarations. Applications supply their own bytecode, configuration and entrypoint.

```sh
git tag hhvm-runtime-v1 <commit>
git push origin refs/tags/hhvm-runtime-v1
```

The workflow summary and the `hhvm-runtime.json` artifact contain the digest-pinned image URI. ECR also provides the immutable tag `git-<full commit SHA>`. Releasing the same commit again reuses the published image. A consumer with ECR pull access can use the digest in both its compiler and runtime stages.

```Dockerfile
ARG HHVM_IMAGE
FROM ${HHVM_IMAGE} AS compiler
WORKDIR /src
COPY app/ ./
RUN hh check /src
RUN mkdir /repo && hhvm --hphp --input-dir /src --output-dir /repo

FROM ${HHVM_IMAGE}
COPY --from=compiler /repo/hhvm.hhbc /app/hhvm.hhbc
```

## Infrastructure

Deploy `build/runtime/stack.yml` in the build account with `CAPABILITY_IAM`. It uses the account’s GitHub OIDC provider and creates the `hhvm-runtime` CodeBuild project, its roles and log group, and an immutable private ECR repository of the same name. Set the GitHub repository variables `AWS_REGION` and `HHVM_RUNTIME_RELEASE_ROLE_ARN` (the stack’s `ReleaseRoleArn` output). Each cross-account consumer needs ECR pull permissions on both its IAM role and the repository policy.

The release requests three hours per build. Check `builds[0].timeoutInMinutes` in the CodeBuild `batch-get-builds` response for the effective limit. The default allowance is five starts per UTC calendar month. When moving the builder, record the old project's starts in `HHVM_RUNTIME_PRIOR_ATTEMPTS`, for example `{"2026-12":2}`. During troubleshooting, setting `RUNTIME_TROUBLESHOOTING_ACCOUNT` to the build account’s 12-digit ID suspends the attempt limit. Removing it restores the limit. The AWS project enforces its separate monthly spend cap.
