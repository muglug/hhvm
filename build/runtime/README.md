# Release an ARM64 HHVM runtime for flags

Choose a commit on `muglug/hhvm` master and push a new numbered tag, for example:

```sh
git tag flags-runtime-v1 <commit>
git push origin refs/tags/flags-runtime-v1
```

The release action starts CodeBuild in the HHVM builds AWS project in Ohio. The worker compiles HHVM, runs the packaged binary and publishes the image to the website project's private ECR repository, `flags-hhvm`. The immutable image tag includes the full source commit. Re-running a release whose image already exists reuses its digest.

The release workflow allows five AWS build starts per UTC calendar month. It reads CodeBuild history before starting a worker. Failed, stopped and retried builds each use one attempt. Reusing a published image uses none. When moving the worker, stop new builds in the old account and set the repository variable `RUNTIME_PRIOR_ATTEMPTS` to its UTC month and start count, for example `{"2026-12":1}`. Those attempts count toward the same limit and expire on month rollover. Each build times out after three hours. The HHVM builds project has a separate $20 monthly AWS spend limit.

During build troubleshooting, set the GitHub repository variable `RUNTIME_TROUBLESHOOTING_ACCOUNT` to the build account’s 12-digit ID to suspend its attempt limit. Delete the variable to restore the limit. AWS records every build and enforces the project's monthly spend limit throughout.

A separate GitHub job commits that digest to `muglug/flags` main. Its existing deployment workflow compiles HHBC, tests the application and deploys the resulting app image. Release numbers increase monotonically. Revert the digest update in flags to roll back.

## Infrastructure

Deploy `build/runtime/stack.yml` in the build account with the website's account ID as `RuntimeRegistryAccount`. The stack creates the GitHub OIDC provider, release role, CodeBuild project, worker role and its log group. In the website account, grant the stack's worker role ECR push access on `flags-hhvm` and the release role `ecr:DescribeImages` there. The build project has no access to the website host or SQLite data.

Set the HHVM repository variables `AWS_REGION`, `RUNTIME_BUILD_ROLE_ARN` and `RUNTIME_REGISTRY_ACCOUNT`. Restrict the GitHub environment `flags-runtime-promotion` to the `flags-runtime-v*` tag pattern. Its `FLAGS_RUNTIME_DEPLOY_KEY` secret is the private half of a write-enabled deploy key for the flags repository. Only trusted maintainers should be able to create release tags.
