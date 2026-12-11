# ARM64 HHVM runtime

A tag such as `hhvm-runtime-v1` on a commit of `muglug/hhvm` master starts **Publish ARM64 HHVM runtime**. GitHub authenticates with OIDC. An on-demand 32-vCPU Graviton EC2 instance compiles HHVM and the Rust Hack typechecker from the same revision on ARM64 and publishes them to private ECR in the HHVM builds account. The Ubuntu image provides `hhvm` and `hh check`, including the checker's built-in Hack declarations. Applications supply their own bytecode, configuration and entrypoint.

```sh
git tag hhvm-runtime-v1 <commit>
git push origin refs/tags/hhvm-runtime-v1
```

The EC2 builder runs the full HHVM `quick` and `slow` suites against the newly built runtime. A failure in either suite stops the build before the image is published.

The workflow summary and the `hhvm-runtime.json` artifact contain the digest-pinned image URI. ECR keeps immutable `git-<full commit SHA>` and numbered release tags. The highest published release number also has the moving tag `latest`. Consumers can resolve `latest` to a digest when they start their own builds. Releasing the same commit again reuses the published image. A consumer with ECR pull access can use the digest in both its compiler and runtime stages.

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

The existing `hhvm-runtime` stack owns the private ECR repository, where only the `latest` tag can move. Deploy `ec2-stack.yml` as `hhvm-ec2-build-worker` in HHVM builds with `CAPABILITY_IAM` and the `Vpc`, `Subnet` and Ubuntu 24.04 ARM64 `Image` parameters. The subnet needs outbound internet. Set the GitHub variables `AWS_REGION` and `HHVM_EC2_RELEASE_ROLE_ARN` (the worker stack’s `ReleaseRoleArn` output). Grant each consumer ECR pull permissions on its IAM role and include its role ARN in the repository stack’s `ConsumerRoleArns` parameter.

Each new source revision gets a `c8g.8xlarge` with 32 compiler jobs and a 120 GiB encrypted scratch volume. Logs are in `/hhvm/runtime/ec2` under the instance ID. Shutdown terminates the instance and deletes its disk on success, failure, or the three-hour watchdog. The release reuses an existing digest when a commit has already been published.

The serialized tag workflow normally allows five launches per UTC month. Reservations appear in `/hhvm/runtime/attempts`. The check also counts that month's earlier CodeBuild runs and the previous builder's starts recorded in `HHVM_RUNTIME_PRIOR_ATTEMPTS`. A matching `RUNTIME_TROUBLESHOOTING_ACCOUNT` suspends the count limit for that account. The AWS project's separate monthly spending cap still applies.
